module

public import Asn1
public import Ber
public import Asn1Time
import all Asn1
import all Ber
import all Asn1Time
import all Calendar
import all Endian

/-!
# X.509 certificates

Sources: [RFC 5280](https://www.rfc-editor.org/rfc/rfc5280), in the basic encoding rules of
[X.690 (02/2021)][X.690] (spec/encoding/asn1's `Ber`); the
encoders write the distinguished encoding (`Asn1`):
- `Certificate`, `TBSCertificate`:
  [§4.1](https://www.rfc-editor.org/rfc/rfc5280#section-4.1); an encoder leaves out a component
  equal to its `DEFAULT` ([X.690] §11.5)
- `AlgorithmIdentifier`: [§4.1.1.2](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.1.2)
- `OpenValue`, `universalContents?`, `OpenValue.ofBer?`: the `ANY DEFINED BY` of `parameters`
  ([§4.1.1.2](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.1.2)) and the `AttributeValue` of §4.1.2.4, with the contents octets of [X.690] §8.2 to
  §8.23
- `Version`: [§4.1.2.1](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.1)
- `algorithmsMatch`, `comparedParameters`:
  [§4.1.2.3](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.3)
- `Name`: [§4.1.2.4](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.4)
- `rdnValid`: its
  `SIZE (1..MAX)` and the order of [X.690] §11.6
- `attributeValueTags`, `attributeValueOfBer?`, `attributeValue?`: the `AttributeValue` of [§4.1.2.4](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.4)
- `rdnDecodes`: a `RelativeDistinguishedName` of [§4.1.2.4](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.4)
- `bmpCodeUnits`, `universalCodeUnits`: the BMPString and UniversalString encodings of [X.690]
  §8.23
- `transcode`: [RFC 4518 §2.1](https://www.rfc-editor.org/rfc/rfc4518#section-2.1)
- `Time`, `Validity`: [§4.1.2.5](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.5)
  (spec/encoding/asn1time)
- `SubjectPublicKeyInfo`, `Certificate.keyAlgorithmShort`:
  [§4.1.2.7](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.7)
- `keyDecodersRest`, `keyDecodersRead`: the identifier, length and end-of-contents octets of [X.690] §8.1.2.4, §8.1.3.5
  and §8.1.5
- `TBSCertificate.optionalTail`: `issuerUniqueID` and `subjectUniqueID`,
  [§4.1.2.8](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.8)
- `Extension`, `extensionsDistinct`, `extensionTlv?`:
  [§4.2](https://www.rfc-editor.org/rfc/rfc5280#section-4.2)
- `idCeSubjectAltName`:
  [§4.2.1.6](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.6)
- `extensionsToTlv`, `extensionsOfTlv?`, `extensionsValid`, `extensionValue?`,
  `taggedExtensions`: `Extensions` in the ASN.1 of [§4.1](https://www.rfc-editor.org/rfc/rfc5280#section-4.1)
- `idCeExtKeyUsage`, `idKpServerAuth`, `keyPurposes?`:
  [§4.2.1.12](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.12)
- `Certificate.ofParts`, `decodePrefix`, `decode`: [§4.1](https://www.rfc-editor.org/rfc/rfc5280#section-4.1)
- `readsBack`, `Certificate.Valid`: the
  distinguished encoding ([X.690] §11)
- File: the `appendixC1` example in `X509Theorems.lean`: [Appendix C.1](https://www.rfc-editor.org/rfc/rfc5280#appendix-C.1)

The value of `parameters` and of an `AttributeValue` is an `OpenValue`: its type depends on the OID
before it. The value of an `extnValue` is kept as encoded.

[X.690]: https://www.itu.int/rec/T-REC-X.690-202102-I/en
-/

namespace Spec.X509

open Spec.Asn1 (Tlv maxLengthOctets tagBool tagInt tagNull tagOid tagOctetString tagSequence tagSet
  tagUtf8 tagPrintable tagTeletex tagIa5 tagUniversalString tagBmp oidArcsOk intOctets intOfOctets
  booleanOctet sortedLex primitive? isTagged optionalComponent oidTlv oid? intTlv int? decodeOid
  encodeOid BitString readBer berString? berImplicitString? berBoolean berSequence? berSequenceOf?
  berSetOf? berExplicit? readTlv sequence? readBerIdentifier readBerLength)
open Spec.Asn1Time (TimeType format)
open Spec.Calendar (DateTime)

/-! ### `OpenValue` -/

/-- A value whose type depends on the OID before it: the tag number and the contents octets of a
value of a universal type other than SEQUENCE and SET, or the octets of any other value. -/
-- OpenSSL deviates from RFC 5280 §4.1: it decodes BER, and keeps a SEQUENCE, a SET and a value of
-- another class as the octets received.
public inductive OpenValue where
  | primitive (tagNumber : Nat) (contents : List UInt8)
  | encoded (octets : List UInt8)
  deriving Repr, @[expose] DecidableEq, Inhabited

/-- The value as a TLV in the form of its distinguished encoding. -/
public def OpenValue.toTlv? : OpenValue → Option Tlv
  | .primitive tagNumber contents => some (Tlv.primitive tagNumber contents)
  | .encoded octets => Spec.Asn1.readBerDistinguished octets

public def OpenValue.encode : OpenValue → List UInt8
  | .primitive tagNumber contents => (Tlv.primitive tagNumber contents).encode
  | .encoded octets => octets

def tagEnumerated : Nat := 0x0A

/-- The contents octets of a TLV of a universal type other than SEQUENCE and SET, if they are a
value of the type: BOOLEAN, INTEGER, ENUMERATED, NULL and OBJECT IDENTIFIER of the primitive form,
the octets of a string of the constructed form. -/
-- X.690 §§8.23.7–8.23.8 give the four- and two-octet character widths. For the validity times
-- of RFC 5280 §4.1.2.5, this decoder checks only their minimum lengths.
def universalContents? (t : Tlv) : Option (List UInt8) :=
  let n := t.tagNumber
  if n = tagBool then (primitive? n t).filter (·.length = 1)
  else if n = tagInt ∨ n = tagEnumerated then
    (primitive? n t).filter fun c => intOctets (intOfOctets c) = c
  else if n = tagNull then (primitive? n t).filter (·.isEmpty)
  else if n = tagOid then (primitive? n t).filter fun c => (decodeOid c).isSome
  else if n = Spec.Asn1.tagBitString then
    ((berString? n t).bind BitString.ofBer?).map BitString.contents
  else if n = tagBmp then (berString? n t).filter (·.length % 2 = 0)
  else if n = tagUniversalString then (berString? n t).filter (·.length % 4 = 0)
  else if n = TimeType.utc.tag then (berString? n t).filter (13 ≤ ·.length)
  else if n = TimeType.generalized.tag then (berString? n t).filter (15 ≤ ·.length)
  else berString? n t

/-- The value of a TLV with its octets. -/
public def OpenValue.ofBer? (t : Tlv) (octets : List UInt8) : Option OpenValue :=
  if t.tagClass ≠ .universal then some (.encoded octets)
  else if t.tagNumber = tagSequence ∨ t.tagNumber = tagSet then
    if t.constructed then some (.encoded octets) else none
  else (universalContents? t).map (.primitive t.tagNumber)

/-- A value of a distinguished encoding that `read` reads back. -/
def readsBack (read : Tlv → List UInt8 → Option OpenValue) (v : OpenValue) : Bool :=
  match readTlv v.encode with
  | some (t, []) =>
    decide (t.tagNumber < Spec.Asn1.tagNumberBound) && t != ⟨.universal, false, 0, []⟩ &&
      read t v.encode == some v
  | _ => false

public def OpenValue.valid (v : OpenValue) : Bool := readsBack OpenValue.ofBer? v

/-! ### `Version` -/

public inductive Version where
  | v1
  | v2
  | v3
  deriving Repr, @[expose] DecidableEq, Inhabited

public def Version.toInt : Version → Int
  | .v1 => 0
  | .v2 => 1
  | .v3 => 2

public def Version.ofInt? (i : Int) : Option Version := [Version.v1, .v2, .v3].find? (·.toInt = i)

/-- `v1` (0) is the `DEFAULT`, so it is not encoded. -/
def versionComponent (v : Int) : Option Tlv :=
  if v = Version.v1.toInt then none else some (Tlv.explicit 0 (intTlv v))

/-- The version, given the `[0]` component if there is one. -/
-- OpenSSL deviates from RFC 5280 §4.1.2.1: it accepts any INTEGER.
def versionOfComponent? : Option Tlv → Option Int
  | none => some Version.v1.toInt
  | some v => (berExplicit? 0 v).bind (int? ·.1)

/-! ### `AlgorithmIdentifier` -/

public structure AlgorithmIdentifier where
  algorithm : List Nat
  parameters : Option OpenValue
  deriving Repr, @[expose] DecidableEq, Inhabited

public def AlgorithmIdentifier.toTlv (a : AlgorithmIdentifier) : Tlv :=
  ⟨.universal, true, tagSequence,
    (oidTlv a.algorithm).encode ++ (a.parameters.map (·.encode)).getD []⟩

public def AlgorithmIdentifier.ofTlv? (t : Tlv) : Option AlgorithmIdentifier :=
  match berSequence? t with
  | some [(o, _)] => (oid? o).map fun algorithm => { algorithm, parameters := none }
  | some [(o, _), (p, octets)] => do
    some { algorithm := ← oid? o, parameters := some (← OpenValue.ofBer? p octets) }
  | _ => none

public def AlgorithmIdentifier.valid (a : AlgorithmIdentifier) : Bool :=
  oidArcsOk a.algorithm && a.parameters.all OpenValue.valid

/-! ### `Name` -/

/-- Big-endian pairs of octets, each a Unicode scalar value. -/
def bmpCodeUnits : List UInt8 → Option (List Nat)
  | [] => some []
  | a :: b :: r =>
    let cp := Spec.Endian.beValue [a, b]
    if cp.isValidChar then (bmpCodeUnits r).map (cp :: ·) else none
  | [_] => none

/-- Big-endian groups of four octets, each a Unicode scalar value. -/
def universalCodeUnits : List UInt8 → Option (List Nat)
  | [] => some []
  | a :: b :: c :: d :: r =>
    let cp := Spec.Endian.beValue [a, b, c, d]
    if cp.isValidChar then (universalCodeUnits r).map (cp :: ·) else none
  | _ => none

/-- The string types that are read as characters. -/
public def stringTypes : List Nat :=
  [tagUtf8, tagPrintable, tagTeletex, tagIa5, tagBmp, tagUniversalString]

/-- The characters of a string of `stringTypes`. -/
public def transcode (tagNumber : Nat) (contents : List UInt8) : Option (List Char) :=
  if tagNumber = tagUtf8 then contents.toByteArray.utf8Decode?.map Array.toList
  else if tagNumber = tagBmp then (bmpCodeUnits contents).map (·.map Char.ofNat)
  else if tagNumber = tagUniversalString then (universalCodeUnits contents).map (·.map Char.ofNat)
  -- Unspecified in RFC 4518 §2.1; OpenSSL's choice: a TeletexString is read as Latin-1.
  -- OpenSSL deviates from X.680 §41: it does not check the character sets of PrintableString and
  -- IA5String, and reads them as Latin-1 too.
  else some (contents.map (Char.ofNat ·.toNat))

public structure AttributeTypeAndValue where
  type : List Nat
  value : OpenValue
  deriving Repr, @[expose] DecidableEq, Inhabited

public abbrev RelativeDistinguishedName := List AttributeTypeAndValue

public abbrev RDNSequence := List RelativeDistinguishedName

public structure Name where
  rdnSequence : RDNSequence
  deriving Repr, @[expose] DecidableEq, Inhabited

public def AttributeTypeAndValue.toTlv (a : AttributeTypeAndValue) : Tlv :=
  ⟨.universal, true, tagSequence, (oidTlv a.type).encode ++ a.value.encode⟩

def rdnToTlv (r : RelativeDistinguishedName) : Tlv :=
  Tlv.setOf (r.map AttributeTypeAndValue.toTlv)

public def Name.toTlv (n : Name) : Tlv := Tlv.sequence (n.rdnSequence.map rdnToTlv)

/-- The universal tags of an `AttributeValue`. -/
-- Unspecified in RFC 5280 §4.1.2.4 for the attribute types it does not define; OpenSSL's choice.
def attributeValueTags : List Nat :=
  [3, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 28, 29, 30]

/-- An `AttributeValue`, without reading its characters. -/
-- OpenSSL deviates from RFC 5280 §4.1.2.4 (Appendix A.1): whatever the attribute type, it accepts
-- any of these tags and any length, so a UTF8String countryName or an empty commonName decodes.
def attributeValueOfBer? (t : Tlv) (octets : List UInt8) : Option OpenValue :=
  if t.tagClass = .universal ∧ t.tagNumber ∈ attributeValueTags then OpenValue.ofBer? t octets
  else none

/-- An `AttributeValue`, whose characters can be read if it is a string of `stringTypes`. -/
def attributeValue? (t : Tlv) (octets : List UInt8) : Option OpenValue :=
  (attributeValueOfBer? t octets).filter fun
    | .primitive n contents => !stringTypes.contains n || (transcode n contents).isSome
    | .encoded _ => true

def AttributeTypeAndValue.ofTlv? (t : Tlv) : Option AttributeTypeAndValue :=
  match berSequence? t with
  | some [(o, _), (v, octets)] => do some { type := ← oid? o, value := ← attributeValue? v octets }
  | _ => none

-- OpenSSL deviates from RFC 5280 §4.1.2.4: it accepts an empty `RelativeDistinguishedName`.
def rdnOfTlv? (t : Tlv) : Option RelativeDistinguishedName :=
  (berSetOf? t).bind (·.mapM (AttributeTypeAndValue.ofTlv? ·.1))

/-- A `RelativeDistinguishedName` that is decoded but not read (`nameRelativeToCRLIssuer`). -/
-- OpenSSL deviates from X.680 §41: it does not read the values, so a UTF8String need not be UTF-8.
public def rdnDecodes (t : Tlv) : Bool :=
  (berSetOf? t).any (·.all fun (a, _) => match berSequence? a with
    | some [(o, _), (v, octets)] => (oid? o).isSome && (attributeValueOfBer? v octets).isSome
    | _ => false)

public def Name.ofTlv? (t : Tlv) : Option Name :=
  (berSequenceOf? t).bind fun rdns => (rdns.mapM (rdnOfTlv? ·.1)).map Name.mk

/-- Not empty, and the encodings of the attributes in ascending order. -/
def rdnValid (r : RelativeDistinguishedName) : Bool :=
  !r.isEmpty && r.all (fun a => oidArcsOk a.type && readsBack attributeValue? a.value) &&
    sortedLex (r.map fun a => a.toTlv.encode)

public def Name.valid (n : Name) : Bool := n.rdnSequence.all rdnValid

/-! ### `Validity` -/

/-- A time as received: its type and its octets. -/
public structure Time where
  type : TimeType
  contents : List UInt8
  deriving Repr, @[expose] DecidableEq, Inhabited

public def Time.toTlv (t : Time) : Tlv := Tlv.primitive t.type.tag t.contents

-- OpenSSL deviates from RFC 5280 §4.1.2.5: it decodes a time of any octets that
-- `universalContents?` admits, and reads it only where it uses it (`Time.value?`).
public def Time.ofTlv? (t : Tlv) : Option Time :=
  if t.tagClass = .universal then
    match TimeType.ofTag t.tagNumber with
    | some type => (universalContents? t).map fun contents => { type, contents }
    | none => none
  else none

/-- The time, or `none` if the octets are not one. -/
public def Time.value? (t : Time) : Option DateTime := Spec.Asn1Time.parse t.type.tag t.contents

public def Time.valid (t : Time) : Bool := t.value?.isSome

/-- The instant OpenSSL orders the time by (`Spec.Asn1Time.instant?`), or `none`. -/
public def Time.instant? (t : Time) : Option Int := Spec.Asn1Time.instant? t.type.tag t.contents

public structure Validity where
  notBefore : Time
  notAfter : Time
  deriving Repr, @[expose] DecidableEq, Inhabited

def Validity.toTlv (v : Validity) : Tlv := Tlv.sequence [v.notBefore.toTlv, v.notAfter.toTlv]

def Validity.ofTlv? (t : Tlv) : Option Validity :=
  match berSequence? t with
  | some [(nb, _), (na, _)] => do
    some { notBefore := ← Time.ofTlv? nb, notAfter := ← Time.ofTlv? na }
  | _ => none

def Validity.valid (v : Validity) : Bool := v.notBefore.valid && v.notAfter.valid

/-! ### `SubjectPublicKeyInfo` -/

public structure SubjectPublicKeyInfo where
  algorithm : AlgorithmIdentifier
  subjectPublicKey : BitString
  /-- Whether it was received as its DER encoding. -/
  receivedAsDer : Bool := true
  /-- Whether OpenSSL's key decoders read it as received (`keyDecodersRead`). -/
  keyDecodable : Bool := true
  deriving Repr, @[expose] DecidableEq, Inhabited

public def SubjectPublicKeyInfo.toTlv (s : SubjectPublicKeyInfo) : Tlv :=
  Tlv.sequence [s.algorithm.toTlv, s.subjectPublicKey.toTlv]

def bitStringOfTlv? (t : Tlv) : Option BitString :=
  (berString? Spec.Asn1.tagBitString t).bind BitString.ofBer?

public def SubjectPublicKeyInfo.ofTlv? (t : Tlv) : Option SubjectPublicKeyInfo :=
  match berSequence? t with
  | some [(a, _), (k, _)] => do
    some { algorithm := ← AlgorithmIdentifier.ofTlv? a, subjectPublicKey := ← bitStringOfTlv? k }
  | _ => none

/-- The octets after the TLV at the front of `bs` as OpenSSL's key decoders read it, header by
header: each with at most 5 octets of tag number and at most 4 length octets after its first
octet, and a definite length within the octets; a value of the definite form is skipped, one of
the indefinite form is read header by header, and a header of tag number 0 and length 0 ends a
level of the indefinite form, whatever its class and form. -/
-- OpenSSL deviates from X.690 §8.1.2.4, §8.1.3.5 and §8.1.5: its key decoders read a
-- `SubjectPublicKeyInfo` again with these rules (OpenSSL as built for 32-bit targets), and it does
-- not decode a key whose `SubjectPublicKeyInfo` as received they do not read whole (`publicKey`).
def keyDecodersRest (bs : List UInt8) : Option (List UInt8) := go (bs.length + 1) bs 0
where
  go : Nat → List UInt8 → Nat → Option (List UInt8)
    | 0, _, _ => none
    | steps + 1, bs, levels => do
      let (_, constructed, tagNumber, afterTag) ← readBerIdentifier bs
      let (length, rest) ← readBerLength afterTag
      if bs.length - afterTag.length > 6 ∨ afterTag.length - rest.length > 5 then none
      else match length with
        | none => if constructed then go steps rest (levels + 1) else none
        | some n =>
          if rest.length < n then none
          else if 0 < levels ∧ n = 0 ∧ tagNumber = 0 then
            if levels = 1 then some rest else go steps rest (levels - 1)
          else if levels = 0 then some (rest.drop n)
          else go steps (rest.drop n) levels

/-- Whether OpenSSL's key decoders read `octets` whole (`keyDecodersRest`). -/
public def keyDecodersRead (octets : List UInt8) : Bool := keyDecodersRest octets == some []

/-- A `SubjectPublicKeyInfo` received as `octets`. -/
def SubjectPublicKeyInfo.ofReceived? (t : Tlv) (octets : List UInt8) : Option SubjectPublicKeyInfo :=
  (SubjectPublicKeyInfo.ofTlv? t).map fun s =>
    { s with receivedAsDer := s.toTlv.encode == octets, keyDecodable := keyDecodersRead octets }

/-- Values of their types, received as its DER encoding, which OpenSSL's key decoders read. -/
public def SubjectPublicKeyInfo.valid (s : SubjectPublicKeyInfo) : Bool :=
  s.algorithm.valid && s.subjectPublicKey.valid && s.receivedAsDer && s.keyDecodable &&
    keyDecodersRead s.toTlv.encode

/-! ### `Extension` -/

public structure Extension where
  extnID : List Nat
  critical : Bool
  extnValue : List UInt8
  deriving Repr, @[expose] DecidableEq, Inhabited

def Extension.toTlv (e : Extension) : Tlv :=
  Tlv.sequence ([oidTlv e.extnID] ++
    (if e.critical then [Tlv.primitive tagBool [booleanOctet true]] else []) ++
    [Tlv.primitive tagOctetString e.extnValue])

-- OpenSSL deviates from X.690 §11.1: it takes any contents octet other than 0 as TRUE.
-- OpenSSL deviates from X.690 §11.5: it accepts `critical` FALSE encoded.
def Extension.ofTlv? (t : Tlv) : Option Extension :=
  match berSequence? t with
  | some [(o, _), (v, _)] => do
    some { extnID := ← oid? o, critical := false, extnValue := ← berString? tagOctetString v }
  | some [(o, _), (c, _), (v, _)] => do
    some { extnID := ← oid? o, critical := ← (primitive? tagBool c).bind berBoolean,
           extnValue := ← berString? tagOctetString v }
  | _ => none

public def Extension.valid (e : Extension) : Bool := oidArcsOk e.extnID

/-- `Extensions` without a tag. -/
public def extensionsToTlv (es : List Extension) : Tlv := Tlv.sequence (es.map Extension.toTlv)

-- OpenSSL deviates from RFC 5280 §4.1: it accepts an empty `Extensions`.
public def extensionsOfTlv? (t : Tlv) : Option (List Extension) :=
  (berSequenceOf? t).bind (·.mapM (Extension.ofTlv? ·.1))

/-- `SIZE (1..MAX)`: present means not empty. -/
public def extensionsValid (es : List Extension) : Bool := !es.isEmpty && es.all Extension.valid

/-- The `extnValue` of the first extension with this `extnID`. -/
public def extensionValue? (es : List Extension) (extnID : List Nat) : Option (List UInt8) :=
  (es.find? (·.extnID == extnID)).map (·.extnValue)

public def taggedExtensions (n : Nat) (es : List Extension) : Tlv := Tlv.explicit n (extensionsToTlv es)

public def taggedExtensions? (n : Nat) (t : Tlv) : Option (List Extension) :=
  (berExplicit? n t).bind (extensionsOfTlv? ·.1)

/-! ### `TBSCertificate` and `Certificate` -/

public structure TBSCertificate where
  version : Int
  serialNumber : Int
  signature : AlgorithmIdentifier
  issuer : Name
  validity : Validity
  subject : Name
  subjectPublicKeyInfo : SubjectPublicKeyInfo
  issuerUniqueID : Option BitString
  subjectUniqueID : Option BitString
  extensions : Option (List Extension)
  deriving Repr, @[expose] DecidableEq, Inhabited

/-- The components after `subjectPublicKeyInfo`, each only when present. -/
def TBSCertificate.optionalTail (t : TBSCertificate) : List Tlv :=
  (t.issuerUniqueID.map (BitString.implicit 1)).toList ++
    (t.subjectUniqueID.map (BitString.implicit 2)).toList ++
    (t.extensions.map (taggedExtensions 3)).toList

public def TBSCertificate.toTlv (t : TBSCertificate) : Tlv :=
  Tlv.sequence ((versionComponent t.version).toList ++
    [intTlv t.serialNumber, t.signature.toTlv, t.issuer.toTlv, t.validity.toTlv,
      t.subject.toTlv, t.subjectPublicKeyInfo.toTlv] ++ t.optionalTail)

def implicitBitString? (n : Nat) (t : Tlv) : Option BitString :=
  (berImplicitString? n t).bind BitString.ofBer?

def TBSCertificate.ofTlv? (t : Tlv) : Option TBSCertificate :=
  (berSequence? t).bind fun received =>
  let (versionT, components) := optionalComponent (isTagged 0 ·.1) received
  (versionOfComponent? (versionT.map Prod.fst)).bind fun version =>
  match components with
  | (serialT, _) :: (signatureT, _) :: (issuerT, _) :: (validityT, _) :: (subjectT, _) ::
      (spkiT, spkiOctets) :: tail =>
    let (issuerUniqueIDT, tail) := optionalComponent (isTagged 1) (tail.map Prod.fst)
    let (subjectUniqueIDT, tail) := optionalComponent (isTagged 2) tail
    let (extensionsT, tail) := optionalComponent (isTagged 3) tail
    if tail = [] then do
      some { version,
             -- Unspecified in RFC 5280 §4.1.2.2, which limits issuers to positive serial numbers
             -- of at most 20 octets and advises readers to handle zero and negative numbers;
             -- OpenSSL's choice: any length.
             serialNumber := ← int? serialT,
             signature := ← AlgorithmIdentifier.ofTlv? signatureT,
             issuer := ← Name.ofTlv? issuerT, validity := ← Validity.ofTlv? validityT,
             subject := ← Name.ofTlv? subjectT,
             subjectPublicKeyInfo := ← SubjectPublicKeyInfo.ofReceived? spkiT spkiOctets,
             issuerUniqueID := ← issuerUniqueIDT.mapM (implicitBitString? 1),
             subjectUniqueID := ← subjectUniqueIDT.mapM (implicitBitString? 2),
             extensions := ← extensionsT.mapM (taggedExtensions? 3) }
    else none
  | _ => none

public def TBSCertificate.valid (t : TBSCertificate) : Bool :=
  (Version.ofInt? t.version).isSome &&
  -- OpenSSL deviates from RFC 5280 §4.1.2.4: it accepts an empty issuer.
  t.signature.valid && t.issuer.valid && t.validity.valid && t.subject.valid &&
    t.subjectPublicKeyInfo.valid &&
    -- OpenSSL deviates from RFC 5280 §4.1.2.8: it accepts unique identifiers in a v1 certificate.
    t.issuerUniqueID.all BitString.valid && t.subjectUniqueID.all BitString.valid &&
    -- OpenSSL deviates from RFC 5280 §4.1.2.9: it accepts extensions in a v1 or v2 certificate.
    t.extensions.all extensionsValid

/-- A certificate. Two are the same when their values are: the octets of `tbsCertificate` as
received and the values of `signatureAlgorithm` and `signatureValue`, whatever their encoding. -/
-- Unspecified in RFC 5280 §6.1; OpenSSL's choice.
public structure Certificate where
  tbsCertificate : TBSCertificate
  signatureAlgorithm : AlgorithmIdentifier
  signatureValue : BitString
  /-- The octets of `tbsCertificate` as received: the signature is over them. -/
  -- OpenSSL deviates from RFC 5280 §4.1.1.3: it verifies the signature over the octets
  -- received, not over the DER encoding of `tbsCertificate`.
  tbsOctets : List UInt8
  deriving Repr, @[expose] DecidableEq, Inhabited

public def Certificate.toTlv (c : Certificate) : Tlv :=
  Tlv.sequence [c.tbsCertificate.toTlv, c.signatureAlgorithm.toTlv, c.signatureValue.toTlv]

public def Certificate.encode (c : Certificate) : List UInt8 := c.toTlv.encode

/-- A certificate of a `tbsCertificate`, signed over its DER encoding. -/
public def Certificate.ofParts (t : TBSCertificate) (signatureAlgorithm : AlgorithmIdentifier)
    (signatureValue : BitString) : Certificate :=
  { tbsCertificate := t, signatureAlgorithm, signatureValue, tbsOctets := t.toTlv.encode }

public def Certificate.ofTlv? (t : Tlv) : Option Certificate :=
  match berSequence? t with
  | some [(tbsT, tbsOctets), (algT, _), (sigT, _)] => do
    some { tbsCertificate := ← TBSCertificate.ofTlv? tbsT,
           signatureAlgorithm := ← AlgorithmIdentifier.ofTlv? algT,
           signatureValue := ← bitStringOfTlv? sigT, tbsOctets }
  | _ => none

/-- At most 586 contents octets in the OID of the key's algorithm. -/
-- OpenSSL deviates from RFC 5280 §4.1.2.7: it refuses a certificate whose key's algorithm OID has
-- more, as it cannot write that OID as text.
public def Certificate.keyAlgorithmShort (c : Certificate) : Bool :=
  (encodeOid c.tbsCertificate.subjectPublicKeyInfo.algorithm.algorithm).length ≤ 586

/-- A certificate that has a DER encoding: contents short enough for length octets, every value
one of its type, and a key algorithm OID that `decode` takes. -/
@[expose] public def Certificate.Valid (c : Certificate) : Prop :=
  c.toTlv.contents.length < UInt8.size ^ maxLengthOctets ∧ c.tbsCertificate.valid = true ∧
    c.signatureAlgorithm.valid = true ∧ c.signatureValue.valid = true ∧
    c.tbsOctets = c.tbsCertificate.toTlv.encode ∧ c.keyAlgorithmShort = true

public instance (c : Certificate) : Decidable c.Valid := by unfold Certificate.Valid; infer_instance

/-- The certificate at the front of `bs`, and the octets after it. -/
public def decodePrefix (bs : List UInt8) : Option (Certificate × List UInt8) := do
  let (t, rest) ← readBer bs
  let c ← Certificate.ofTlv? t
  if c.keyAlgorithmShort then some (c, rest) else none

public def decode (bs : List UInt8) : Option Certificate :=
  match decodePrefix bs with
  | some (c, []) => some c
  | _ => none

/-! ### Rules between fields -/

/-- The parameters as they are compared: a BIT STRING without its unused bits count. -/
-- OpenSSL deviates from RFC 5280 §4.1.2.3: two BIT STRINGs of the same octets are the same
-- parameters.
def comparedParameters : Option OpenValue → Option OpenValue
  | some (.primitive n contents) =>
    some (.primitive n (if n = Spec.Asn1.tagBitString then contents.drop 1 else contents))
  | p => p

public def Certificate.algorithmsMatch (c : Certificate) : Bool :=
  let a := c.tbsCertificate.signature
  let b := c.signatureAlgorithm
  a.algorithm == b.algorithm && comparedParameters a.parameters == comparedParameters b.parameters

public def idCeSubjectAltName : List Nat := [2, 5, 29, 17]

/-- No two extensions have the same `extnID`. -/
public def extensionsDistinct (es : List Extension) : Bool := decide (es.map (·.extnID)).Nodup

public def idCeExtKeyUsage : List Nat := [2, 5, 29, 37]
public def idKpServerAuth : List Nat := [1, 3, 6, 1, 5, 5, 7, 3, 1]

/-- The value that an `extnValue` encodes. -/
public def extensionTlv? (extnValue : List UInt8) : Option Tlv :=
  -- OpenSSL deviates from RFC 5280 §4.1 (`extnValue`): it decodes BER, and ignores the octets
  -- after the value.
  Spec.Asn1.readBerDistinguished extnValue

/-- The `KeyPurposeId`s of an `extKeyUsage` extension. -/
public def keyPurposes? (extnValue : List UInt8) : Option (List (List Nat)) :=
  -- OpenSSL deviates from RFC 5280 §4.2.1.12: it accepts an empty `extKeyUsage`.
  (extensionTlv? extnValue).bind fun t => (Spec.Asn1.sequenceOf? t).bind (·.mapM oid?)

end Spec.X509
