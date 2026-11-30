//! Public certificate refresh: a bounded union of authenticated components.
use super::*;
use pgp::ser::Serialize as PgpSerialize;
use std::collections::BTreeMap;

pub const MAX_MERGE_SIGNATURES: usize = 256;
pub const MAX_MERGE_COMPONENTS: usize = 128;
/// Work allowed per input before anything is known about who made it:
/// signature verifications, and bytes hashed by them (the signed component
/// plus the primary key, each time).
pub const MAX_MERGE_VERIFICATIONS: usize = 4 * MAX_MERGE_SIGNATURES;
pub const MAX_MERGE_VERIFIED_BYTES: usize = 16 * outbound::MAX_KEY_INPUT;
fn bounded(cert: &SignedPublicKey) -> Result<(), EngineError> {
    let components =
        cert.details.users.len() + cert.details.user_attributes.len() + cert.public_subkeys.len();
    let signatures = cert.details.revocation_signatures.len()
        + cert.details.direct_signatures.len()
        + cert
            .details
            .users
            .iter()
            .map(|u| u.signatures.len())
            .sum::<usize>()
        + cert
            .details
            .user_attributes
            .iter()
            .map(|u| u.signatures.len())
            .sum::<usize>()
        + cert
            .public_subkeys
            .iter()
            .map(|s| s.signatures.len())
            .sum::<usize>();
    if components > MAX_MERGE_COMPONENTS || signatures > MAX_MERGE_SIGNATURES {
        return Err(EngineError::TooLarge);
    }
    Ok(())
}
fn encoded(value: &impl PgpSerialize) -> Result<Vec<u8>, EngineError> {
    value.to_bytes().map_err(|_| EngineError::Malformed)
}
fn signatures(target: &mut Vec<Signature>, update: Vec<Signature>) -> Result<(), EngineError> {
    let mut unique = BTreeMap::new();
    for sig in target.drain(..).chain(update) {
        unique.insert((created(&sig), encoded(&sig)?), sig);
    }
    *target = unique.into_values().collect();
    Ok(())
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    /// The app's own copy, produced by an earlier merge or import: anything
    /// inconsistent in it is an error.
    Stored,
    /// Downloaded data anyone may have added packets to: what does not
    /// verify, or does not fit the work budget, is not the owner's and is
    /// dropped.
    Update,
}
#[derive(Clone, Copy)]
enum Place {
    Revocation,
    Direct,
    User(usize),
    Attr(usize),
    Sub(usize),
}
fn place(cert: &SignedPublicKey, place: Place) -> &[Signature] {
    match place {
        Place::Revocation => &cert.details.revocation_signatures,
        Place::Direct => &cert.details.direct_signatures,
        Place::User(i) => &cert.details.users[i].signatures,
        Place::Attr(i) => &cert.details.user_attributes[i].signatures,
        Place::Sub(i) => &cert.public_subkeys[i].signatures,
    }
}
fn place_mut(cert: &mut SignedPublicKey, place: Place) -> &mut Vec<Signature> {
    match place {
        Place::Revocation => &mut cert.details.revocation_signatures,
        Place::Direct => &mut cert.details.direct_signatures,
        Place::User(i) => &mut cert.details.users[i].signatures,
        Place::Attr(i) => &mut cert.details.user_attributes[i].signatures,
        Place::Sub(i) => &mut cert.public_subkeys[i].signatures,
    }
}
/// Keeps only the primary key's own signatures, identified by verification,
/// and drops user IDs, attributes and subkeys left without one.
///
/// Work is bounded before anything is verified. Identical copies count once.
/// Signatures naming only other issuers are dropped unverified, except
/// revocations (an issuer subpacket is not authenticated). The rest is
/// verified in this order until the budget is spent: primary-key revocations
/// naming the primary key or no issuer, other such revocations, signatures
/// naming the primary key, issuerless signatures, revocations naming only
/// other issuers. A genuine revocation can therefore be crowded out only by
/// more than `MAX_MERGE_VERIFICATIONS` distinct packets that claim to be the
/// owner's revocations; whoever serves such a copy could as well omit it.
///
/// In the update, whatever does not verify or does not fit the budget is
/// dropped, so added packets can neither veto nor crowd out the owner's
/// revocation. In the stored copy, an owner-issued signature (or any primary
/// revocation or subkey signature) that does not verify is a policy
/// violation, and so is a budget too small for the first three groups or
/// for its primary-key revocations.
fn authenticate(cert: &mut SignedPublicKey, source: Source) -> Result<(), EngineError> {
    let primary_len = encoded(&cert.primary_key)?.len();
    let mut places = vec![(Place::Revocation, 0), (Place::Direct, 0)];
    for (i, user) in cert.details.users.iter().enumerate() {
        places.push((Place::User(i), encoded(&user.id)?.len()));
    }
    for (i, attr) in cert.details.user_attributes.iter().enumerate() {
        places.push((Place::Attr(i), encoded(&attr.attr)?.len()));
    }
    for (i, sub) in cert.public_subkeys.iter().enumerate() {
        places.push((Place::Sub(i), encoded(&sub.key)?.len()));
    }
    // Identical copies are verified once.
    for &(at, _) in &places {
        let mut seen = std::collections::BTreeSet::new();
        let mut unique = Vec::new();
        for sig in place_mut(cert, at).drain(..) {
            if seen.insert(encoded(&sig)?) {
                unique.push(sig);
            }
        }
        *place_mut(cert, at) = unique;
    }
    let primary = &cert.primary_key;
    let mut queue = Vec::new();
    for (p, &(at, _)) in places.iter().enumerate() {
        for (i, sig) in place(cert, at).iter().enumerate() {
            let revocation = matches!(
                sig.typ(),
                Some(
                    SignatureType::KeyRevocation
                        | SignatureType::CertRevocation
                        | SignatureType::SubkeyRevocation
                )
            );
            let named = issued_by(sig, primary);
            let issuerless = sig.issuer_fingerprint().is_empty() && sig.issuer_key_id().is_empty();
            let owner = named || issuerless;
            let rank = match (at, revocation || matches!(at, Place::Revocation), owner) {
                (Place::Revocation, _, true) => 0,
                (_, true, true) => 1,
                (_, false, true) if named => 2,
                (_, false, true) => 3,
                (_, true, false) => 4,
                (_, false, false) => continue,
            };
            queue.push((rank, p, i));
        }
    }
    queue.sort_by_key(|&(rank, ..)| rank);
    let mut keep: Vec<Vec<bool>> = places
        .iter()
        .map(|&(at, _)| vec![false; place(cert, at).len()])
        .collect();
    let (mut verifications, mut hashed) = (0, 0);
    for (rank, p, i) in queue {
        let (at, len) = places[p];
        let sig = &place(cert, at)[i];
        let strict = source == Source::Stored
            && (issued_by(sig, primary) || matches!(at, Place::Revocation | Place::Sub(_)));
        let back = match at {
            Place::Sub(_) => {
                sig.typ() == Some(SignatureType::SubkeyBinding) && sig.key_flags().sign()
            }
            _ => false,
        };
        let steps = 1 + usize::from(back);
        verifications += steps;
        hashed += steps * (primary_len + len);
        if verifications > MAX_MERGE_VERIFICATIONS || hashed > MAX_MERGE_VERIFIED_BYTES {
            if source == Source::Stored && (rank <= 2 || matches!(at, Place::Revocation)) {
                return Err(EngineError::TooLarge);
            }
            continue;
        }
        let verified = self_hash_ok(sig)
            && match at {
                Place::Revocation | Place::Direct => sig.verify_key(primary).is_ok(),
                Place::User(u) => sig
                    .verify_certification(primary, Tag::UserId, &cert.details.users[u].id)
                    .is_ok(),
                Place::Attr(a) => sig
                    .verify_certification(
                        primary,
                        Tag::UserAttribute,
                        &cert.details.user_attributes[a].attr,
                    )
                    .is_ok(),
                Place::Sub(s) => {
                    let key = &cert.public_subkeys[s].key;
                    sig.verify_subkey_binding(primary, key).is_ok()
                        && (!back
                            || sig.embedded_signature().is_some_and(|b| {
                                self_hash_ok(b) && b.verify_primary_key_binding(key, primary).is_ok()
                            }))
                }
            };
        if verified {
            keep[p][i] = true;
        } else if strict {
            return Err(EngineError::PolicyViolation);
        }
    }
    for (&(at, _), keep) in places.iter().zip(keep) {
        let sigs = place_mut(cert, at);
        let mut keep = keep.into_iter();
        sigs.retain(|_| keep.next().unwrap_or(false));
    }
    cert.details.users.retain(|u| !u.signatures.is_empty());
    cert.details.user_attributes.retain(|a| !a.signatures.is_empty());
    cert.public_subkeys.retain(|s| !s.signatures.is_empty());
    Ok(())
}
fn parse(data: &[u8]) -> Result<SignedPublicKey, EngineError> {
    if data.len() > outbound::MAX_KEY_INPUT {
        return Err(EngineError::TooLarge);
    }
    let (mut public, secret) = read_keys(data)?;
    if public.len() != 1 || !secret.is_empty() {
        return Err(EngineError::InvalidOptions);
    }
    public.pop().ok_or(EngineError::Malformed)
}
fn union(merged: &mut SignedPublicKey, update: SignedPublicKey) -> Result<(), EngineError> {
    signatures(
        &mut merged.details.revocation_signatures,
        update.details.revocation_signatures,
    )?;
    signatures(
        &mut merged.details.direct_signatures,
        update.details.direct_signatures,
    )?;
    let mut users = BTreeMap::new();
    for mut user in merged.details.users.drain(..).chain(update.details.users) {
        let entry = users.entry(encoded(&user.id)?).or_insert_with(|| {
            let mut empty = user.clone();
            empty.signatures.clear();
            empty
        });
        signatures(&mut entry.signatures, std::mem::take(&mut user.signatures))?;
    }
    merged.details.users = users.into_values().collect();
    let mut attrs = BTreeMap::new();
    for mut attr in merged
        .details
        .user_attributes
        .drain(..)
        .chain(update.details.user_attributes)
    {
        let entry = attrs.entry(encoded(&attr.attr)?).or_insert_with(|| {
            let mut empty = attr.clone();
            empty.signatures.clear();
            empty
        });
        signatures(&mut entry.signatures, std::mem::take(&mut attr.signatures))?;
    }
    merged.details.user_attributes = attrs.into_values().collect();
    let mut subs = BTreeMap::new();
    for mut sub in merged.public_subkeys.drain(..).chain(update.public_subkeys) {
        let entry = subs.entry(encoded(&sub.key)?).or_insert_with(|| {
            let mut empty = sub.clone();
            empty.signatures.clear();
            empty
        });
        signatures(&mut entry.signatures, std::mem::take(&mut sub.signatures))?;
    }
    merged.public_subkeys = subs.into_values().collect();
    Ok(())
}
fn finish(merged: &SignedPublicKey, now: SystemTime) -> Result<Import, EngineError> {
    let cert = Cert::new(merged);
    match cert.validity(now) {
        Validity::Broken => return Err(EngineError::PolicyViolation),
        Validity::Unsupported => return Err(EngineError::Unsupported),
        _ => {}
    }
    let keys = vec![cert.summary(None, now)];
    let armored = merged
        .to_armored_bytes(ArmorOptions::default())
        .map_err(|_| EngineError::Internal)?;
    if armored.len() > outbound::MAX_KEY_INPUT {
        return Err(EngineError::TooLarge);
    }
    Ok(Import {
        keys,
        armored: Zeroizing::new(armored),
    })
}
/// Merge exactly two public certificates for the same primary packet. No secret
/// material is accepted or produced. Expired/revoked certificates can be refreshed;
/// revocations and older bindings are retained even when replaying a stale copy.
/// Only the primary key's own signatures are kept (see `authenticate`): third-party
/// certifications are dropped from both inputs, as are user IDs, attributes and
/// subkeys left without an owner signature, before the union and the size bounds.
/// When the bounds reject the result but the update carries a new, valid
/// primary-key revocation, the stored copy is returned with that revocation added.
pub fn merge_certificates(
    stored: &[u8],
    update: &[u8],
    now: SystemTime,
) -> Result<Import, EngineError> {
    let mut merged = parse(stored)?;
    let mut update = parse(update)?;
    if encoded(&merged.primary_key)? != encoded(&update.primary_key)? {
        return Err(EngineError::InvalidOptions);
    }
    authenticate(&mut merged, Source::Stored)?;
    authenticate(&mut update, Source::Update)?;
    let stored = merged.clone();
    let revocations = update.details.revocation_signatures.clone();
    let result = bounded(&merged)
        .and_then(|_| bounded(&update))
        .and_then(|_| union(&mut merged, update))
        .and_then(|_| bounded(&merged))
        .and_then(|_| finish(&merged, now));
    match result {
        Err(EngineError::TooLarge)
            if revocations
                .iter()
                .any(|r| !stored.details.revocation_signatures.contains(r)) =>
        {
            let mut revoked = stored;
            signatures(&mut revoked.details.revocation_signatures, revocations)?;
            finish(&revoked, now)
        }
        result => result,
    }
}
