module

public import NameComparison
public import GeneralNames
public import Resources
import all X509

/-!
# The extensions of a certificate

Sources: [RFC 5280 §4.2](https://www.rfc-editor.org/rfc/rfc5280#section-4.2):
- `ExtensionId`, `ExtensionId.oid`: [§4.2.1](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1) and
  [Appendix A.2](https://www.rfc-editor.org/rfc/rfc5280#appendix-A.2). The OID for `ocspNoCheck` comes from
  [RFC 6960 §4.2.2.2.1](https://www.rfc-editor.org/rfc/rfc6960#section-4.2.2.2.1) and the OID for
  `proxyCertInfo` from [RFC 3820 §3.8](https://www.rfc-editor.org/rfc/rfc3820#section-3.8); RFC 3779's
  (spec/pki/resources); `netscapeCertType`: Netscape's certificate type extension, which no current
  standard defines
- `KeyUsage`, `keyUsage?`: [§4.2.1.3](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.3)
- `basicConstraints?`: [§4.2.1.9](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.9)
- `subjectKeyIdentifier?`: [§4.2.1.2](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.2)
- `akidComponent`, `authorityKeyIdentifier?`:
  [§4.2.1.1](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.1)
- `subjectAltName?`: [§4.2.1.6](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.6), with the
  `GeneralName`s of spec/pki/nameconstr
- `nameConstraintsComponent`, `nameConstraints?`:
  [§4.2.1.10](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.10)
- `distributionPointNameComponent`, `distributionPointComponent`, `distributionPointNameDecodes`,
  `crlDistributionPointsDecode`:
  [§4.2.1.13](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.13)
- `proxyCertInfoDecodes`: [RFC 3820 §3.8](https://www.rfc-editor.org/rfc/rfc3820#section-3.8)
- `ExtensionId.rule`, `ExtensionId.recognized`: §4.2, with
  [§4.2.1.4](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.4),
  [§4.2.1.5](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.5),
  [§4.2.1.11](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.11),
  [§4.2.1.12](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.12) and
  [§4.2.1.14](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.14).
  [RFC 9618 §6.5](https://www.rfc-editor.org/rfc/rfc9618#section-6.5) covers disabled policy checking.
-/

namespace Spec.CertChain

open Spec.Asn1 (Tlv encodeOid tagSet tagUtf8 tagPrintable tagTeletex tagIa5 tagUniversalString
  tagBmp tagInt tagNull tagOid tagBool tagOctetString sortLex decodeOid BitString oidTlv
  primitive? sequence? isTagged isUniversal optionalComponent int? bitString?
  berImplicitString? readBer readBerBy elementsWith readBerHeader berString? berSequence?
  berSequenceWith?)
open Spec.X509 (Name AttributeTypeAndValue RelativeDistinguishedName Extension TBSCertificate
  Certificate AlgorithmIdentifier SubjectPublicKeyInfo idCeSubjectAltName extensionsDistinct
  OpenValue stringTypes transcode rdnDecodes nameKey namesMatch)
open Spec.NameConstr (Form GeneralName Subtree generalNames? generalNamesBer subtrees? subtreesBer)

/-- `id-ce.n`, `2.5.29.n`. -/
def idCe (n : Nat) : List Nat := [2, 5, 29, n]
/-- `id-pkix.n`, `1.3.6.1.5.5.7.n`. -/
def idPkix (n : List Nat) : List Nat := [1, 3, 6, 1, 5, 5, 7] ++ n

/-- The extensions of a certificate that OpenSSL knows on the path. -/
public inductive ExtensionId where
  | subjectKeyIdentifier | keyUsage | subjectAltName | issuerAltName | basicConstraints
  | nameConstraints | cRLDistributionPoints | certificatePolicies | policyMappings
  | authorityKeyIdentifier | policyConstraints | extKeyUsage | inhibitAnyPolicy
  | ocspNoCheck | proxyCertInfo | ipAddrBlocks | autonomousSysIds | netscapeCertType
  deriving @[expose] DecidableEq

/-- The bits of a `KeyUsage`. -/
public inductive KeyUsage where
  | digitalSignature | nonRepudiation | keyEncipherment | dataEncipherment | keyAgreement
  | keyCertSign | cRLSign | encipherOnly | decipherOnly
  deriving @[expose] DecidableEq

public def KeyUsage.bit : KeyUsage → Nat
  | .digitalSignature => 0
  | .nonRepudiation => 1
  | .keyEncipherment => 2
  | .dataEncipherment => 3
  | .keyAgreement => 4
  | .keyCertSign => 5
  | .cRLSign => 6
  | .encipherOnly => 7
  | .decipherOnly => 8

/-- The bits of Netscape's certificate type. -/
public inductive NetscapeCertType where
  | sslClient | sslServer | smime | objectSigning | sslCa | smimeCa | objectSigningCa
  deriving @[expose] DecidableEq

public def NetscapeCertType.bit : NetscapeCertType → Nat
  | .sslClient => 0
  | .sslServer => 1
  | .smime => 2
  | .objectSigning => 3
  | .sslCa => 5
  | .smimeCa => 6
  | .objectSigningCa => 7

/-- The named bits of a `KeyUsage`, or of another BIT STRING with named bits. -/
public def keyUsage? (extnValue : List UInt8) : Option (List UInt8) :=
  (Spec.X509.extensionTlv? extnValue).bind fun t =>
    (bitString? t).bind fun b => if b.valid then some b.bytes else none

/-- Bit `i` of a BIT STRING; the bits after its end are 0. -/
public def bitAt (bytes : List UInt8) (i : Nat) : Bool :=
  (bytes.getD (i / 8) 0).toNat.testBit (7 - i % 8)

public structure BasicConstraints where
  cA : Bool
  pathLenConstraint : Option Nat
  deriving Repr, @[expose] DecidableEq, Inhabited

/-- A `BasicConstraints`, whose `cA` is `DEFAULT FALSE`. -/
public def basicConstraints? (extnValue : List UInt8) : Option BasicConstraints :=
  -- OpenSSL deviates from X.690 §11.1: it takes any contents octet other than 0 as TRUE.
  -- OpenSSL deviates from X.690 §11.5: it accepts `cA` FALSE encoded.
  let cA? (t : Tlv) : Option Bool :=
    (primitive? tagBool t).bind fun v => if v.length = 1 then some (v != [0]) else none
  let pathLen (t : Tlv) : Option Nat :=
    (int? t).bind fun n => if 0 ≤ n then some n.toNat else none
  match (Spec.X509.extensionTlv? extnValue).bind sequence? with
  | some [] => some ⟨false, none⟩
  | some [c] =>
    match cA? c with
    | some cA => some ⟨cA, none⟩
    | none => (pathLen c).map (⟨false, some ·⟩)
  | some [c, p] => (cA? c).bind fun cA => (pathLen p).map (⟨cA, some ·⟩)
  | _ => none

public def subjectKeyIdentifier? (extnValue : List UInt8) : Option (List UInt8) :=
  (Spec.X509.extensionTlv? extnValue).bind (primitive? tagOctetString)

/-! ### Extensions with `GeneralName`s -/

/-- The entries of a `GeneralNames`. -/
public def subjectAltName? (extnValue : List UInt8) : Option (List GeneralName) :=
  -- OpenSSL deviates from RFC 5280 §4.2.1.6: it accepts an empty `subjectAltName`.
  (generalNamesBer extnValue).bind fun (t, _) =>
    if isUniversal Spec.Asn1.tagSequence t then generalNames? t else none

public structure AuthorityKeyIdentifier where
  keyIdentifier : Option (List UInt8)
  authorityCertIssuer : Option (List GeneralName)
  authorityCertSerialNumber : Option Int

/-- A component of an `AuthorityKeyIdentifier` at the front of `bs`: its `authorityCertIssuer [1]`
a `GeneralNames`. -/
def akidComponent (bs : List UInt8) : Option (Tlv × List UInt8) :=
  if readBerHeader bs matches some (.context, _, 1, _, _) then generalNamesBer bs else readBer bs

public def authorityKeyIdentifier? (extnValue : List UInt8) : Option AuthorityKeyIdentifier := do
  let cs ← (readBerBy akidComponent extnValue).bind (berSequenceWith? akidComponent ·.1)
  let (keyIdentifier, cs) := optionalComponent (isTagged 0) (cs.map (·.1))
  let (issuer, cs) := optionalComponent (isTagged 1) cs
  let (serial, cs) := optionalComponent (isTagged 2) cs
  if cs ≠ [] ∨ serial.any (·.constructed) then none
  some ⟨← keyIdentifier.mapM (berImplicitString? 0), ← issuer.mapM generalNames?,
    ← serial.mapM fun n => int? (Tlv.primitive tagInt n.contents)⟩

/-- A component of a `NameConstraints` at the front of `bs`: its `permittedSubtrees [0]` and
`excludedSubtrees [1]` `GeneralSubtrees`. -/
def nameConstraintsComponent (bs : List UInt8) : Option (Tlv × List UInt8) :=
  if readBerHeader bs matches some (.context, _, 0, _, _) | some (.context, _, 1, _, _) then
    subtreesBer bs
  else readBer bs

/-- The subtrees of `permittedSubtrees [0]` and `excludedSubtrees [1]` of a `nameConstraints`
extension, critical or not. -/
public def nameConstraints? (extnValue : List UInt8) : Option (List Subtree) := do
  let cs ← (readBerBy nameConstraintsComponent extnValue).bind
    (berSequenceWith? nameConstraintsComponent ·.1)
  let (permitted, cs) := optionalComponent (isTagged 0) (cs.map (·.1))
  let (excluded, cs) := optionalComponent (isTagged 1) cs
  if cs ≠ [] then none
  some ((← permitted.mapM (subtrees? false)).getD [] ++ (← excluded.mapM (subtrees? true)).getD [])

/-- A component of a `distributionPoint [0]` at the front of `bs`: its `fullName [0]` a
`GeneralNames`. -/
def distributionPointNameComponent (bs : List UInt8) : Option (Tlv × List UInt8) :=
  if readBerHeader bs matches some (.context, _, 0, _, _) then generalNamesBer bs else readBer bs

/-- A component of a `DistributionPoint` at the front of `bs`: its `distributionPoint [0]`, and its
`cRLIssuer [2]` a `GeneralNames`. -/
def distributionPointComponent (bs : List UInt8) : Option (Tlv × List UInt8) :=
  match readBerHeader bs with
  | some (.context, _, 0, _, _) => readBerBy distributionPointNameComponent bs
  | some (.context, _, 2, _, _) => generalNamesBer bs
  | _ => readBer bs

/-- A `distributionPoint [0]`: a `fullName [0]` or a `nameRelativeToCRLIssuer [1]`. -/
def distributionPointNameDecodes (t : Tlv) : Bool :=
  t.constructed && match elementsWith distributionPointNameComponent t.contents with
  | some [(name, _)] =>
    if isTagged 0 name then (generalNames? name).isSome
    else isTagged 1 name && rdnDecodes { name with tagClass := .universal, tagNumber := tagSet }
  | _ => false

/-- A `CRLDistributionPoints` whose every `DistributionPoint` has a `distributionPoint` or a
`cRLIssuer`. -/
def crlDistributionPointsDecode (extnValue : List UInt8) : Bool :=
  -- OpenSSL deviates from RFC 5280 §4.2.1.13: it accepts an empty `CRLDistributionPoints`; and
  -- from X.690 §8.10.1, as `generalNames?`.
  let distributionPoint := readBerBy distributionPointComponent
  (readBerBy distributionPoint extnValue).any fun (t, _) => isUniversal Spec.Asn1.tagSequence t &&
    (elementsWith distributionPoint t.contents).any (·.all fun (dp, _) =>
      match (berSequenceWith? distributionPointComponent dp).map (·.map (·.1)) with
      | some cs =>
        let (name, cs) := optionalComponent (isTagged 0) cs
        let (reasons, cs) := optionalComponent (isTagged 1) cs
        let (issuer, cs) := optionalComponent (isTagged 2) cs
        cs.isEmpty && name.all distributionPointNameDecodes &&
          -- OpenSSL deviates from RFC 5280 §4.2.1.13 (X.690 §10.2): `reasons` is read as BER.
          reasons.all (fun r => ((berImplicitString? 1 r).bind BitString.ofBer?).isSome) &&
          issuer.all (generalNames? · |>.isSome) &&
          (name.isSome || issuer.any fun i => (generalNames? i).any (!·.isEmpty))
      | none => false)

/-- A `ProxyCertInfoExtension`: an optional `pCPathLenConstraint`, then a `ProxyPolicy` of a
`policyLanguage` and an optional `policy`. -/
def proxyCertInfoDecodes (extnValue : List UInt8) : Bool :=
  let policyOk (p : Tlv) : Bool :=
    match sequence? p with
    | some [l] => (Spec.Asn1.oid? l).isSome
    | some [l, q] => (Spec.Asn1.oid? l).isSome && (primitive? tagOctetString q).isSome
    | _ => false
  match (Spec.X509.extensionTlv? extnValue).bind sequence? with
  | some [p] => policyOk p
  | some [n, p] => (int? n).isSome && policyOk p
  | _ => false

/-- The extension's identifier, whether it may be critical, and its value check during issuer selection. -/
structure ExtensionRule where
  oid : List Nat
  acceptsCritical : Bool
  checkValue : Option (List UInt8 → Bool)

-- RFC 5280 §4.2.1.3 requires at least one set bit. OpenSSL tests the first two octets,
-- including the unnamed bits following decipherOnly.
def keyUsageDecodes (v : List UInt8) : Bool :=
  (keyUsage? v).any fun bits => (bits.take 2).any (· != 0)

open Spec.Resources in
/-- The extensions OpenSSL knows on a certificate path, in ExtensionId order. -/
-- RFC 3779 §§2.2.2 and 3.2.2 recommend marking the resource extensions critical.
-- OpenSSL also recognizes critical OCSP no-check and Netscape certificate type.
def ExtensionId.rule : ExtensionId → ExtensionRule
  | .subjectKeyIdentifier => ⟨idCe 14, false, some (subjectKeyIdentifier? · |>.isSome)⟩
  | .keyUsage => ⟨idCe 15, true, some keyUsageDecodes⟩
  | .subjectAltName => ⟨Spec.X509.idCeSubjectAltName, true, some (subjectAltName? · |>.isSome)⟩
  | .issuerAltName => ⟨idCe 18, false, none⟩
  | .basicConstraints => ⟨idCe 19, true, some (basicConstraints? · |>.isSome)⟩
  | .nameConstraints => ⟨idCe 30, true, some (nameConstraints? · |>.isSome)⟩
  -- OpenSSL deviates from RFC 5280 §4.2: it accepts a critical cRLDistributionPoints, though the
  -- client checks no revocation (§6.1.3 (a) (3)).
  | .cRLDistributionPoints => ⟨idCe 31, true, some crlDistributionPointsDecode⟩
  -- OpenSSL deviates from RFC 9618 §6.5: with policy checking disabled, the client accepts
  -- critical policy extensions. In this mode the validator must reject them.
  | .certificatePolicies => ⟨idCe 32, true, none⟩
  | .policyMappings => ⟨idCe 33, true, none⟩
  | .authorityKeyIdentifier => ⟨idCe 35, false, some (authorityKeyIdentifier? · |>.isSome)⟩
  | .policyConstraints => ⟨idCe 36, true, none⟩
  | .extKeyUsage => ⟨Spec.X509.idCeExtKeyUsage, true, some (Spec.X509.keyPurposes? · |>.isSome)⟩
  | .inhibitAnyPolicy => ⟨idCe 54, true, none⟩
  | .ocspNoCheck => ⟨idPkix [48, 1, 5], true, none⟩
  -- Unspecified in RFC 3820 §3.8; OpenSSL refuses a proxyCertInfo that does not decode.
  | .proxyCertInfo => ⟨idPkix [1, 14], false, some proxyCertInfoDecodes⟩
  | .ipAddrBlocks => ⟨idPeIpAddrBlocks, true, some (ipAddrBlocks? · |>.isSome)⟩
  | .autonomousSysIds => ⟨idPeAutonomousSysIds, true, some (asIdentifiers? · |>.isSome)⟩
  | .netscapeCertType => ⟨[2, 16, 840, 1, 113730, 1, 1], true, some (keyUsage? · |>.isSome)⟩

public def ExtensionId.oid (e : ExtensionId) : List Nat := e.rule.oid

/-- Whether this extension may be critical. -/
public def ExtensionId.recognized (e : ExtensionId) : Bool := e.rule.acceptsCritical

public def ExtensionId.all : List ExtensionId :=
  [.subjectKeyIdentifier, .keyUsage, .subjectAltName, .issuerAltName, .basicConstraints,
    .nameConstraints, .cRLDistributionPoints, .certificatePolicies, .policyMappings,
    .authorityKeyIdentifier, .policyConstraints, .extKeyUsage, .inhibitAnyPolicy, .ocspNoCheck,
    .proxyCertInfo, .ipAddrBlocks, .autonomousSysIds, .netscapeCertType]

public def ExtensionId.ofOid? (oid : List Nat) : Option ExtensionId := all.find? (·.oid = oid)

/-- The extension `e` of a certificate. -/
public def extension? (t : TBSCertificate) (e : ExtensionId) : Option (List UInt8) :=
  Spec.X509.extensionValue? (t.extensions.getD []) e.oid

/-- The extensions that OpenSSL decodes: each is there at most once and decodes. -/
-- Unspecified in RFC 5280 §6.1; OpenSSL's choice: no certificate is the issuer of, or issued by,
-- a certificate whose extensions do not decode.
public def extensionsDecode (c : Certificate) : Bool :=
  let es := c.tbsCertificate.extensions.getD []
  let has (e : ExtensionId) : Bool := es.any (·.extnID == e.oid)
  ExtensionId.all.all (fun e => e.rule.checkValue.all fun decode =>
      match es.filter (·.extnID == e.oid) with
      | [] => true
      | [x] => decode x.extnValue
      | _ => false) &&
    -- RFC 3820 §3.4 and §3.7: a proxy certificate has no alternative names and is no CA.
    (!has .proxyCertInfo || !has .subjectAltName && !has .issuerAltName &&
      !((extension? c.tbsCertificate .basicConstraints).bind basicConstraints?).any (·.cA))

end Spec.CertChain
