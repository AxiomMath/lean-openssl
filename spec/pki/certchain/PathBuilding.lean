module

public import Extensions
public import Signature
public import OpenSslOidRegistry

/-!
# Path building

Sources: [RFC 5280](https://www.rfc-editor.org/rfc/rfc5280): the path that
[§6.1](https://www.rfc-editor.org/rfc/rfc5280#section-6.1) takes as its input, with the trust
anchor as a certificate ([RFC 5937 §2](https://www.rfc-editor.org/rfc/rfc5937#section-2)):
- `Failure`: §6.1, and the reason of
  [§6.1.6](https://www.rfc-editor.org/rfc/rfc5280#section-6.1.6)
- `validityFailure`: [§4.1.2.5](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.5) and
  [§6.1.3](https://www.rfc-editor.org/rfc/rfc5280#section-6.1.3) (a) (2)
- `authorityKeyIdentifierFits`: [§4.2.1.1](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.1)
-/

namespace Spec.CertChain

open Spec.X509 (Certificate extensionsDistinct nameKey namesMatch)
open Spec.Keys (publicKey signatureFitsKey)

/-- Why path validation fails. -/
public inductive Failure where
  /-- No path to a trust anchor. -/
  | noIssuer
  /-- A certificate above the end-entity certificate is no CA, or a path length is too long. -/
  | notCa
  /-- A certificate may not serve the purpose. -/
  | purpose
  /-- An extension: twice, critical and not recognized, a proxy certificate, or a name outside
  the name constraints. -/
  | extension
  /-- OpenSSL's error without a reason of its own: too many names to check against the name
  constraints, or a name constraint that it cannot decode, or a key that is the point at
  infinity. -/
  | unspecified
  /-- A key or a signature algorithm that is too weak. -/
  | weak
  /-- The end-entity certificate is not for the reference identifier. -/
  | identity
  | revoked
  | signature
  | notYetValid
  | expired
  /-- A validity time that is not a time. -/
  | unreadableTime
  /-- A key with `specifiedCurve` parameters. -/
  | explicitParameters
  deriving Repr, @[expose] DecidableEq

/-- The failure of the validity period at `now`, both ends included. -/
-- RFC 5280 §4.1.2.5: a notAfter of 99991231235959Z means no expiration date.
public def validityFailure (now : Spec.Calendar.DateTime) (c : Certificate) : Option Failure :=
  let v := c.tbsCertificate.validity
  match v.notBefore.value? with
  | none => some .unreadableTime
  | some notBefore =>
    if now.seconds < notBefore.seconds then some .notYetValid
    else
      match v.notAfter.value? with
      | none => some .unreadableTime
      | some notAfter =>
        if notAfter.seconds ≠ (⟨9999, 12, 31, 23, 59, 59⟩ : Spec.Calendar.DateTime).seconds ∧
            notAfter.seconds < now.seconds then
          some .expired
        else none

public def selfIssued (c : Certificate) : Bool :=
  namesMatch c.tbsCertificate.issuer c.tbsCertificate.subject

/-- The `authorityKeyIdentifier` of `c` fits the certificate `issuer` (§4.2.1.1): its key
identifier is the `subjectKeyIdentifier` of `issuer`, its serial number that of `issuer`, and
the first directory name of its `authorityCertIssuer` the issuer of `issuer`. -/
def authorityKeyIdentifierFits (issuer c : Certificate) : Bool :=
  match (extension? c.tbsCertificate .authorityKeyIdentifier).bind authorityKeyIdentifier? with
  | none => true
  | some akid =>
    (match akid.keyIdentifier,
        (extension? issuer.tbsCertificate .subjectKeyIdentifier).bind subjectKeyIdentifier? with
      | some k, some s => k == s
      | _, _ => true) &&
    akid.authorityCertSerialNumber.all (· == issuer.tbsCertificate.serialNumber) &&
    (((akid.authorityCertIssuer.getD []).find? (·.form == .directoryName)).all fun g =>
      nameKey issuer.tbsCertificate.issuer == some g.value)

/-- The signature algorithm of `c` is one for the key of `issuer`. -/
def signatureFitsIssuer (issuer c : Certificate) : Bool :=
  (publicKey issuer.tbsCertificate.subjectPublicKeyInfo).any
    (signatureFitsKey c.tbsCertificate.signature)

/-- OpenSSL's self-signed certificate: self-issued, and its own issuer by
`authorityKeyIdentifierFits` and `signatureFitsIssuer`; the signature is not checked. -/
-- Unspecified in RFC 5280 §6.1; OpenSSL's choice.
public def selfSigned (c : Certificate) : Bool :=
  extensionsDecode c && selfIssued c && authorityKeyIdentifierFits c c && signatureFitsIssuer c c

/-- OpenSSL's test whether `issuer` issued `c`, before it checks the signature. -/
-- Unspecified in RFC 5280 §6.1; OpenSSL's choice: a certificate with the issuer and serial
-- number of `c` is taken as `c` itself.
def likelyIssued (issuer c : Certificate) : Bool :=
  namesMatch issuer.tbsCertificate.subject c.tbsCertificate.issuer && extensionsDecode issuer &&
    extensionsDecode c &&
    if namesMatch issuer.tbsCertificate.issuer c.tbsCertificate.issuer &&
        issuer.tbsCertificate.serialNumber == c.tbsCertificate.serialNumber then
      selfSigned issuer
    else authorityKeyIdentifierFits issuer c && signatureFitsIssuer issuer c

/-! ## Building the chain -/

-- Sent certificates are separate copies even when their contents match. The trust store
-- deduplicates anchors by value.
inductive Copy where
  | endEntity
  | sent (i : Nat)
  | anchor (a : Certificate)
  deriving DecidableEq

/-- An unknown extension before the scan stops requires a key for duplicate detection. -/
-- Unspecified in RFC 5280 §4.2; OpenSSL's choice (crypto/x509/v3_purp.c:461-545).
def drawsOnRead (c : Certificate) : Bool :=
  let es := c.tbsCertificate.extensions.getD []
  let known := es.takeWhile (Spec.OpenSslOidRegistry.knownOid ·.extnID)
  known.length < es.length && extensionsDistinct known &&
    known.all fun e => !e.critical || (ExtensionId.ofOid? e.extnID).any (·.recognized) ||
      e.extnID == ExtensionId.proxyCertInfo.oid

/-- Each copy needs at most one 16-byte key during the search. -/
def recordRead (copy : Copy) (c : Certificate) : StateM (List Copy) Unit :=
  modify fun keys => if !keys.contains copy && drawsOnRead c then copy :: keys else keys

def expiresLater (d b : Certificate) : Bool :=
  match d.tbsCertificate.validity.notAfter.instant?, b.tbsCertificate.validity.notAfter.instant? with
  | some x, some y => y < x
  | _, _ => false

/-- Choose the first valid issuer, or the one with the latest expiry if none is valid. -/
-- Unspecified in RFC 5280 §6.1; OpenSSL's choice. Equal expiry times keep the first issuer.
def bestIssuer (now : Spec.Calendar.DateTime) (eligible : Certificate → Bool) :
    List (Copy × Certificate) → Option Certificate → StateM (List Copy) (Option Certificate)
  | [], best => pure best
  | (copy, d) :: rest, best => do
    recordRead copy d
    if !eligible d then bestIssuer now eligible rest best
    else if (validityFailure now d).isNone then return some d
    else bestIssuer now eligible rest (if best.all (expiresLater d) then some d else best)

-- Unspecified in RFC 5280 §6.1; OpenSSL's choice: at most 100 certificates between the
-- end-entity certificate and the trust anchor.
def maxDepth : Nat := 101

/-- Extend the chain greedily, trying trust anchors before certificates sent by the peer. -/
-- Unspecified in RFC 5280 §6.1; OpenSSL's choice.
def extend (now : Spec.Calendar.DateTime) (anchors sent : List Certificate) :
    Nat → List Certificate → Bool → StateM (List Copy) (Option (List Certificate))
  | 0, _, _ | _, [], _ => pure none
  | fuel + 1, top :: below, trusted => do
    let chain := top :: below
    if maxDepth < chain.length then return none
    let sameSubject := fun (d : Certificate) =>
      namesMatch d.tbsCertificate.subject top.tbsCertificate.issuer
    let candidates := (anchors.filter sameSubject).map fun a => (Copy.anchor a, a)
    match ← bestIssuer now (likelyIssued · top) candidates none with
    | some a =>
      if selfSigned top then return if a = top then some chain else none
      -- Unspecified in RFC 5280 §6.1.1 (d), where any trusted certificate can be the trust
      -- anchor; OpenSSL's choice: the path goes on until it reaches a self-signed one.
      if selfSigned a then return some (a :: chain)
      extend now anchors sent fuel (a :: chain) true
    | none =>
      if trusted || selfSigned top then return none
      let candidates := sent.zipIdx.map fun (d, i) => (Copy.sent i, d)
      -- For a self-issued leaf OpenSSL examines only candidates with the matching subject.
      let candidates := if below.isEmpty && selfIssued top then candidates.filter (sameSubject ·.2)
        else candidates
      let some d ← bestIssuer now (fun d => !chain.contains d && likelyIssued d top) candidates none
        | return none
      extend now anchors sent fuel (d :: chain) false

/-- The leaf-first path, if found, and the number of public draws, including on failure. -/
-- OpenSSL 4.1.0 reads same-subject anchors when the trust store compares them. The reference
-- implementation reads them here.
public def buildPathWithDraws (now : Spec.Calendar.DateTime) (anchors sent : List Certificate)
    (endEntity : Certificate) : Option (List Certificate) × Nat :=
  let search := do
    recordRead .endEntity endEntity
    extend now anchors sent (maxDepth + 2) [endEntity] false
  let (path, keys) := search.run []
  (path.map List.reverse, keys.length)

/-- The path from the end-entity certificate to a self-signed trust anchor. -/
public def buildPath (now : Spec.Calendar.DateTime) (anchors sent : List Certificate)
    (endEntity : Certificate) : Option (List Certificate) :=
  (buildPathWithDraws now anchors sent endEntity).1

end Spec.CertChain
