module

public import PathBuilding
public import EcdsaDraws
import all X509

/-!
# Certification path validation

Sources: [RFC 5280](https://www.rfc-editor.org/rfc/rfc5280), with the updates of
[RFC 9549 §2.2](https://www.rfc-editor.org/rfc/rfc9549#section-2.2) and
[RFC 9598 §6](https://www.rfc-editor.org/rfc/rfc9598#section-6) to email name constraints.

Public keys and signatures: spec/pki/keys; names: spec/pki/x509 (`namesMatch`); the extensions:
`Extensions.lean`; path building: `PathBuilding.lean`.

- `certificateNames`, `nameCount`: [§4.2.1.10](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.10)
- `uriHost`: the `authority` of [RFC 3986 §3.2](https://www.rfc-editor.org/rfc/rfc3986#section-3.2)
- `caForm`, `checkExtensions`: §4.2, [§6.1.4](https://www.rfc-editor.org/rfc/rfc5280#section-6.1.4)
  (k) to (o) and [§6.1.5](https://www.rfc-editor.org/rfc/rfc5280#section-6.1.5) (f)
- `checkSignaturesAndTimes`: [§6.1.3](https://www.rfc-editor.org/rfc/rfc5280#section-6.1.3) (a) (1) and (2), with
  [§4.1.1.2](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.1.2)
- `checkNameConstraints`: [§6.1.3](https://www.rfc-editor.org/rfc/rfc5280#section-6.1.3) (b) and (c),
  with the subtrees of [§6.1.4](https://www.rfc-editor.org/rfc/rfc5280#section-6.1.4) (g)
- `checkResources`: [RFC 3779 §2.3](https://www.rfc-editor.org/rfc/rfc3779#section-2.3) and
  [§3.3](https://www.rfc-editor.org/rfc/rfc3779#section-3.3) (spec/pki/resources)

- `validatePath`: [RFC 5280 §6.1](https://www.rfc-editor.org/rfc/rfc5280#section-6.1).
  The TLS client skips the revocation check in §6.1.3 (a) (3).
-/

namespace Spec.CertChain

open Spec.Asn1 (Tlv encodeOid tagSet tagUtf8 tagPrintable tagTeletex tagIa5 tagUniversalString
  tagBmp tagInt tagNull tagOid tagBool tagOctetString sortLex decodeOid BitString oidTlv
  primitive? sequence? isTagged isUniversal optionalComponent int? bitString?
  berImplicitString? readBer berElements readBerHeader berExplicit? berString? berSequence?)
open Spec.X509 (Name AttributeTypeAndValue RelativeDistinguishedName Extension TBSCertificate
  Certificate AlgorithmIdentifier SubjectPublicKeyInfo idCeSubjectAltName extensionsDistinct
  OpenValue stringTypes transcode rdnDecodes nameKey namesMatch)
open Spec.NameConstr (Form GeneralName Subtree generalNames? subtrees?)
open Spec.Modarith (os2ip)
open Spec.Keys (PublicKey publicKey explicitParameters certificateSignedByWith signatureFitsKey
  verifySignature)

/-! ## The names of a certificate -/

/-- The host of a URI, or `none` for a URI without an authority. -/
def uriHost (uri : List UInt8) : Option (List UInt8) :=
  let c (ch : Char) : UInt8 := ch.toUInt8
  let schemeChar (b : UInt8) : Bool :=
    Spec.Byte.isAsciiAlpha b || Spec.Byte.isAsciiDigit b || b == c '+' || b == c '-' || b == c '.'
  -- OpenSSL deviates from RFC 3986 §2: it truncates at a raw NUL, which is outside the URI grammar.
  let uri := uri.takeWhile (· != 0)
  let afterScheme := uri.drop (uri.takeWhile schemeChar).length
  let authority := (afterScheme.drop 3).takeWhile fun b => b != c '/' && b != c '?' && b != c '#'
  -- OpenSSL deviates from RFC 3986 §3.2: it splits at the first `@` and accepts another in the host.
  let hostPort :=
    if authority.contains (c '@') then (authority.dropWhile (· != c '@')).drop 1 else authority
  let host :=
    if hostPort.head? == some (c '[') then hostPort.takeWhile (· != c ']') ++ [c ']']
    else hostPort.takeWhile (· != c ':')
  let port := hostPort.drop host.length
  -- OpenSSL deviates from RFC 3986 §3.2.3: the port has one digit or more, and its value modulo
  -- 2^32 (2^32 - 1 from 2^64 on) is at most 65535.
  let portOk := port.isEmpty ||
    port.head? == some (c ':') && (Spec.Byte.decimalVal port.tail).any fun p =>
      (if p < 2 ^ 64 then p % 2 ^ 32 else 2 ^ 32 - 1) ≤ 65535
  if (uri.head?.any Spec.Byte.isAsciiAlpha) && afterScheme.take 3 == [c ':', c '/', c '/'] &&
      host.isPrefixOf hostPort && portOk then
    -- OpenSSL deviates from RFC 5280 §4.2.1.10: it also takes a host that is empty or an IP
    -- address.
    some host
  else none

/-- A URI as its host, and `badSyntax` without one. -/
def presentedName (g : GeneralName) : GeneralName :=
  if g.form = .uri then
    match uriHost g.value with
    | some host => { g with value := host }
    | none => { g with badSyntax := true }
  else g

/-- `pkcs-9-at-emailAddress`. -/
def idEmailAddress : List Nat := [1, 2, 840, 113549, 1, 9, 1]

/-- The names that §6.1.3 (b) and (c) check. -/
def certificateNames (t : TBSCertificate) : Option (List GeneralName) := do
  -- RFC 5280 §4.2.1.10 applies directoryName constraints to a nonempty subject.
  let subject ← if t.subject.rdnSequence.all (·.isEmpty) then some []
    else (nameKey t.subject).map fun key => [{ form := .directoryName, value := key }]
  -- RFC 9598 §6 applies email constraints to both the subject and its alternative names.
  let emails := t.subject.rdnSequence.flatten.filterMap fun a =>
    if a.type = idEmailAddress then
      some (match a.value with
        | .primitive n address =>
          if n = tagIa5 then { form := .email, value := address }
          else { form := .email, value := [], badSyntax := true }
        | .encoded _ => { form := .email, value := [], badSyntax := true })
    else none
  let altNames ← (extension? t .subjectAltName).mapM subjectAltName?
  return subject ++ emails ++ (altNames.getD []).map presentedName

/-- The number of attributes of the subject and of `subjectAltName` entries. -/
def nameCount (t : TBSCertificate) : Nat :=
  t.subject.rdnSequence.flatten.length +
    (((extension? t .subjectAltName).bind subjectAltName?).map List.length).getD 0

/-! ## Path validation -/

/-- OpenSSL's forms of a CA certificate: `basicConstraints` cA TRUE; then, without
`basicConstraints`, a self-signed version 1 certificate, a `keyUsage`, and a Netscape certificate
type with a CA bit (`sslCa`: the bit for TLS). A `keyUsage` without keyCertSign is no CA. Only the
trust anchor may have a form other than `basicConstraints` (`checkExtensions`). -/
-- Unspecified in RFC 5280 §6.1.1 (d) and RFC 5937 §3; OpenSSL's choice: a trust anchor without
-- `basicConstraints` is a CA in these forms.
public inductive CaForm where
  | basicConstraints
  | version1
  | keyUsage
  | netscape (sslCa : Bool)
  deriving @[expose] DecidableEq

public def caForm (c : Certificate) : Option CaForm :=
  let ku := (extension? c.tbsCertificate .keyUsage).bind keyUsage?
  let ns := (extension? c.tbsCertificate .netscapeCertType).bind keyUsage?
  if ku.any (!bitAt · KeyUsage.keyCertSign.bit) then none
  else match (extension? c.tbsCertificate .basicConstraints).bind basicConstraints? with
    -- OpenSSL deviates from RFC 5280 §6.1.4 (k): it also takes a version 1 or 2 certificate with
    -- `basicConstraints` cA TRUE as a CA.
    | some bc => if bc.cA then some .basicConstraints else none
    | none =>
      if c.tbsCertificate.version = Spec.X509.Version.v1.toInt ∧ selfSigned c then some .version1
      else if ku.isSome then some .keyUsage
      else if ns.any fun b => [NetscapeCertType.sslCa, .smimeCa, .objectSigningCa].any (bitAt b ·.bit) then
        some (.netscape (ns.any (bitAt · NetscapeCertType.sslCa.bit)))
      else none

/-- The first failure of the extensions of `chain` (its end-entity certificate first, the trust
anchor last), certificate by certificate; `purpose nonLeaf c`: `c` may serve the purpose. -/
-- Unspecified in RFC 5280 §6.1; OpenSSL's choice: the order of the checks, and the trust anchor
-- is checked like a CA (RFC 5937 §2).
def checkExtensions (purpose : Bool → Certificate → Bool) (chain : List Certificate) :
    Option Failure :=
  let check (c : Certificate) (i : Nat) : Option Failure :=
    let t := c.tbsCertificate
    let es := t.extensions.getD []
    let pathLength := ((chain.drop 1).take (i - 1)).countP (!selfIssued ·)
    -- §4.2
    if !extensionsDistinct es ||
        !es.all (fun e => !e.critical || (ExtensionId.ofOid? e.extnID).any (·.recognized)) ||
        -- Unspecified in RFC 3820 §3.8.2; OpenSSL's choice.
        es.any (·.extnID == ExtensionId.proxyCertInfo.oid) then some .extension
    -- §6.1.4 (k)
    else if 0 < i ∧
        (caForm c = none ∨ i + 1 < chain.length ∧ caForm c ≠ some .basicConstraints) then
      some .notCa
    -- Unspecified in RFC 5280 §6.1; OpenSSL's choice: on a path of two certificates or more, a
    -- key that is the point at infinity (RFC 5480 §2.2: MUST be rejected) fails without a reason
    -- of its own.
    else if 1 < chain.length ∧
        (publicKey t.subjectPublicKeyInfo).any (· matches .ec _ .zero | .ecBinary _ .zero) then
      some .unspecified
    -- Unspecified in RFC 5280 §6.1; OpenSSL's choice: on a path of two certificates or more, a
    -- key with `specifiedCurve` parameters (RFC 5480 §2.1.1: MUST NOT be used) fails, but for an SM2
    -- key (`explicitParameters`).
    else if 1 < chain.length ∧ explicitParameters t.subjectPublicKeyInfo then
      some .explicitParameters
    else if !purpose (0 < i) c then some .purpose
    -- §6.1.4 (l), (m)
    else if (((extension? t .basicConstraints).bind basicConstraints?).bind
        (·.pathLenConstraint)).any (· < pathLength) then some .notCa
    else none
  chain.zipIdx.findSome? fun (c, i) => check c i

/-- The pairs of `chain` of a certificate and its issuer. -/
public def issuedBy (chain : List Certificate) : List (Certificate × Certificate) :=
  chain.zip (chain.drop 1)

/-- Randomness used while building and validating a certificate path. -/
public structure Draws (M : Type → Type) where
  /-- Read private random bytes, or report failure. -/
  priv : Nat → M (Option (List UInt8))
  /-- Read public random bytes, or report failure. -/
  pub : Nat → M (Option (List UInt8))
  /-- A computation that never returns. -/
  loops : {α : Type} → M α

/-- The signature verifier using this connection's private randomness. -/
public def Draws.verifyEcdsa {M : Type → Type} [Monad M] (draws : Draws M) : Spec.Ecdsa.Verifier M :=
  Spec.Ecdsa.verifyOpenSsl draws.priv draws.loops

/-- Check each certificate's validity period and each issuer's signature on its child,
starting at the trust anchor. -/
-- Unspecified in RFC 5280 §6.1.3; OpenSSL's choice: a signature check may draw private bytes.
def checkSignaturesAndTimes {M : Type → Type} [Monad M] (draws : Draws M)
    (now : Spec.Calendar.DateTime) (chain : List Certificate) : M (Option Failure) :=
  -- Unspecified in RFC 5280 §6.1 and §6.2; OpenSSL's choice: the trust anchor's validity period
  -- is checked too.
  match (validityFailure now <$> chain.getLast?).join with
  | some failure => pure (some failure)
  | none => go (issuedBy chain).reverse
where
  go : List (Certificate × Certificate) → M (Option Failure)
    | [] => pure none
    | (c, issuer) :: rest => do
      let spki := issuer.tbsCertificate.subjectPublicKeyInfo
      -- §4.1.1.2
      if !c.algorithmsMatch then return some .signature
      unless ← certificateSignedByWith draws.verifyEcdsa spki c do
        return some .signature
      match validityFailure now c with
      | some failure => return some failure
      | none => go rest

/-- §6.1.3 (b) and (c), from the trust anchor down, with the name constraints of every
certificate above, the trust anchor's included (RFC 5937 §2). -/
def checkNameConstraints (chain : List Certificate) : Option Failure :=
  chain.zipIdx.reverse.findSome? fun (c, i) =>
    let t := c.tbsCertificate
    if 0 < i ∧ selfIssued c then none
    else (chain.drop (i + 1)).reverse.findSome? fun d =>
      (((extension? d.tbsCertificate .nameConstraints).bind nameConstraints?).bind fun ss =>
        -- OpenSSL deviates from RFC 5280 §4.2.1.10: it fails if the number of subtrees times
        -- `nameCount` is above 2^20.
        if 2 ^ 20 < ss.length * nameCount t then some .unspecified
        else match certificateNames t with
          | some names =>
            -- OpenSSL deviates from RFC 5280 §4.2.1.10: an `emailAddress` attribute that is not
            -- an IA5String fails, also without rfc822Name constraints.
            if names.any (fun n => n.form == .email && n.badSyntax) then some .extension
            else match Spec.NameConstr.nameConstraintsCheck ss names with
              | none => none
              | some .constraint => some .extension
              | some .undecodable => some .unspecified
          | none => some .extension)

/-- RFC 3779 §2.3 and §3.3. -/
def checkResources (chain : List Certificate) : Option Failure :=
  let value (e : ExtensionId) (c : Certificate) := extension? c.tbsCertificate e
  if !Spec.Resources.asIdsValid (chain.map fun c =>
      (value .autonomousSysIds c).bind Spec.Resources.asIdentifiers?) then
    some .extension
  else match Spec.Resources.addressesValid (chain.map fun c =>
      (value .ipAddrBlocks c).bind Spec.Resources.ipAddrBlocks?) with
    | .valid => none
    | .invalid => some .extension
    | .unexplained => some .unspecified

/-- Return the first failure when validating the path
at `now`, including the checks supplied by the application. -/
-- Unspecified in RFC 5280 §6.1; OpenSSL's choice: the order of the checks.
-- OpenSSL deviates from RFC 5280 §6.1.3 (a) (3): by default it checks no revocation status, from
-- a CRL or OCSP.
public def validatePath {M : Type → Type} [Monad M] (draws : Draws M)
    (purpose : Bool → Certificate → Bool) (application : List Certificate → Option Failure)
    (now : Spec.Calendar.DateTime) (chain : List Certificate) : M (Option Failure) := do
  match checkExtensions purpose chain <|> application chain with
  | some failure => return some failure
  | none =>
    match ← checkSignaturesAndTimes draws now chain with
    | some failure => return some failure
    | none => return checkNameConstraints chain <|> checkResources chain

end Spec.CertChain
