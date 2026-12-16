module

public import X509
public import NameComparison
public import NameConstr
import all X509

/-!
# Reading `GeneralName`s

Sources: [RFC 5280](https://www.rfc-editor.org/rfc/rfc5280), the extensions that carry
`GeneralName`s read as BER, as received: a value that is not a `GeneralName` in them is read as its
encoding, by the components of its type.
- `generalName?`, `generalNames?`: [§4.2.1.6](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.6),
  with the IMPLICIT tags of [Appendix A.2](https://www.rfc-editor.org/rfc/rfc5280#appendix-A.2)
- `idOnSmtpUtf8Mailbox`: [RFC 9598 §3](https://www.rfc-editor.org/rfc/rfc9598#section-3)
- `subtree?`, `subtrees?`: the `GeneralSubtree` of
  [§4.2.1.10](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.10)
- `generalNameBer`, `generalNamesBer`, `subtreeBer`, `subtreesBer`: these values in BER,
  [X.690 (02/2021)](https://www.itu.int/rec/T-REC-X.690-202102-I/en) §8.1
-/

namespace Spec.NameConstr

open Spec.Asn1 (Tlv tagSet tagUtf8 tagTeletex tagPrintable tagUniversalString tagBmp tagInt tagOid
  primitive? isTagged isUniversal optionalComponent int? berImplicitString? readBer readBerBy
  berElements elementsWith readBerHeader berExplicit? berString? berSequence? decodeOid)
open Spec.X509 (Name nameKey)

def idOnSmtpUtf8Mailbox : List Nat := [1, 3, 6, 1, 5, 5, 7, 8, 9]

/-- A value of the `ANY` of an `otherName` as OpenSSL decodes it by its universal tag: BOOLEAN,
INTEGER, ENUMERATED, NULL and OBJECT IDENTIFIER primitive and well formed, SEQUENCE and SET
constructed, a string collected (`universalContents?`: a BIT STRING of at most 7 unused bits, a
BMPString of an even number of octets, a UniversalString of a multiple of 4, a GeneralizedTime of
15 octets or more and a UTCTime of 13 or more); any other value. -/
-- OpenSSL deviates from RFC 5280 §4.2.1.6: it checks these types also in an `ANY`, and the
-- certificate then does not decode.
def anyValueOk (t : Tlv) : Bool :=
  if t.tagClass ≠ .universal then true
  else if t.tagNumber = Spec.Asn1.tagSequence ∨ t.tagNumber = tagSet then t.constructed
  else (Spec.X509.universalContents? t).isSome

/-- The `ANY` of an `otherName` of the octets `00 00`: the empty primitive value of the universal
tag 0. -/
def eocAny : Tlv := ⟨.universal, false, 0, []⟩

/-- The `type-id` and the value of an `otherName`. -/
-- OpenSSL deviates from X.690 §8.1.5 (and RFC 5280 §4.2.1.6): it reads the value of the
-- `[0] EXPLICIT` by its own header, not as the end of an indefinite `[0]`, and reads the octets
-- `00 00` there, of the definite or the indefinite form, as `eocAny`.
def otherName? (t : Tlv) : Option (List UInt8 × Tlv) := do
  let (o, any) ← if !t.constructed then none else
    match berElements t.contents with
    | some [(o, _), (v, _)] =>
      if isTagged 0 v && v.constructed then
        match berElements v.contents with
        | some [(any, _)] => some (o, any)
        | _ => if v.contents = [0, 0] then some (o, eocAny) else none
      else none
    | _ =>
      -- the indefinite form, whose end-of-contents `berElements` takes for the first `00 00`
      match readBer t.contents with
      | some (o, rest) =>
        if readBerHeader rest matches some (.context, true, 0, none, [0, 0, 0, 0]) then
          some (o, eocAny)
        else none
      | none => none
  let id ← primitive? tagOid o
  if (decodeOid id).isSome ∧ anyValueOk any then some (id, any) else none

/-- One `GeneralName`, or `none` for a value that is not a `GeneralName`. -/
-- OpenSSL deviates from RFC 5280 §4.2.1.6 (X.690 §8.9.2 and §8.11.2): it does not read the
-- components of an `x400Address`, nor of a SEQUENCE, a SET or a value of a class other than
-- universal that is the value of an `otherName`, so their contents octets need not be encodings.
public def generalName? (t : Tlv) : Option GeneralName :=
  let string (form : Form) : Option GeneralName :=
    -- OpenSSL deviates from RFC 5280 §4.2.1.6: it accepts octets above 0x7F in an IA5String.
    (berImplicitString? t.tagNumber t).map fun value => { form, value }
  -- OpenSSL deviates from RFC 5280 §4.2.1.6: it takes an `EDIPartyName` of a `DirectoryString` of a
  -- TeletexString, PrintableString, UniversalString, UTF8String or BMPString only, as `anyValueOk`
  -- checks it, and of the constructed form too.
  let directoryString (n : Nat) (x : Tlv) : Bool :=
    (berExplicit? n x).any fun (d, _) => d.tagClass = .universal &&
      [tagTeletex, tagPrintable, tagUniversalString, tagUtf8, tagBmp].contains d.tagNumber &&
      anyValueOk d
  if t.tagClass ≠ .context then none
  else match t.tagNumber with
  -- otherName
  | 0 => (otherName? t).map fun (id, value) =>
    if decodeOid id = some idOnSmtpUtf8Mailbox then
      match berString? tagUtf8 value with
      | some address => { form := .smtpUtf8Mailbox, value := address }
      | none => { form := .smtpUtf8Mailbox, value := [], badSyntax := true }
    else { form := .other, value := id }
  | 1 => string .email
  | 2 => string .dns
  | 3 => if t.constructed then some { form := .x400Address, value := [] } else none
  -- directoryName, by the key of its `Name` as received, as the TBS subject's
  | 4 => (((berExplicit? 4 t).bind (Name.ofTlv? ·.1)).bind nameKey).map fun key =>
    { form := .directoryName, value := key }
  -- ediPartyName
  | 5 =>
    let ok := t.constructed && match (berElements t.contents).map (·.map (·.1)) with
      | some [p] => directoryString 1 p
      | some [a, p] => directoryString 0 a && directoryString 1 p
      | _ => false
    if ok then some { form := .ediPartyName, value := [] } else none
  | 6 => string .uri
  -- OpenSSL deviates from RFC 5280 §4.2.1.6 and §4.2.1.10: it decodes an iPAddress of any length;
  -- only a name-constraint comparison checks it (`compareForm`).
  | 7 => string .ip
  -- registeredID
  | 8 => if !t.constructed && (decodeOid t.contents).isSome then
      some { form := .registeredId, value := [] } else none
  | _ => none

/-- An `otherName` of the indefinite form whose `[0] EXPLICIT`, of the indefinite form, holds the
octets `00 00` as its value, at the front of `bs`: to its own end-of-contents, as OpenSSL reads it
field by field, where `readBer` ends it at the second `00 00`. -/
-- OpenSSL deviates from X.690 §8.1.5: it reads the components of a SEQUENCE of the indefinite form
-- one by one, the `[0] EXPLICIT`'s one value before its end-of-contents, and a value of `00 00` as
-- the universal tag 0.
def otherNameEocIndef? (bs : List UInt8) : Option (Tlv × List UInt8) :=
  match readBerHeader bs with
  | some (.context, true, 0, none, a) =>
    match readBer a with
    | some (_, r) =>
      match readBerHeader r with
      | some (.context, true, 0, none, r') =>
        if r'.take 6 = [0, 0, 0, 0, 0, 0] then
          some (⟨.context, true, 0, a.take (a.length - (r'.length - 4))⟩, r'.drop 6)
        else none
      | _ => none
    | none => none
  | _ => none

/-- A `GeneralName` at the front of `bs`: `readBer`, but an `otherNameEocIndef?` read as it, as
OpenSSL reads it field by field. -/
def generalNameBer (bs : List UInt8) : Option (Tlv × List UInt8) :=
  otherNameEocIndef? bs <|> readBer bs

/-- A `GeneralNames`, under any tag, at the front of `bs`: of the indefinite form, it ends after
its last `GeneralName` (`generalNameBer`), as OpenSSL reads it. -/
public def generalNamesBer : List UInt8 → Option (Tlv × List UInt8) := readBerBy generalNameBer

/-- The components of a `GeneralNames` or a `GeneralSubtree`, each read by `generalNameBer`. -/
def gnElements := elementsWith generalNameBer

/-- The `GeneralName`s of a `GeneralNames`, under any tag and of either form. -/
-- OpenSSL deviates from X.690 §8.10.1: it reads a SEQUENCE OF of the primitive form by its
-- contents octets.
-- OpenSSL deviates from RFC 5280 §4.2.1.6, §4.2.1.1 and §4.2.1.13: it accepts an empty
-- `GeneralNames` (`SIZE (1..MAX)`) in subjectAltName, authorityCertIssuer, fullName and
-- cRLIssuer.
public def generalNames? (t : Tlv) : Option (List GeneralName) :=
  (gnElements t.contents).bind (·.mapM (generalName? ·.1))

/-- The `minimum [0]` or `maximum [1]` of a `GeneralSubtree`. -/
-- OpenSSL deviates from RFC 5280 §4.2.1.10 (`BaseDistance ::= INTEGER (0..MAX)`): it reads any
-- INTEGER, and takes a negative one as present.
def baseDistance? (n : Nat) (t : Tlv) : Option Int :=
  if isTagged n t ∧ t.constructed = false then int? (Tlv.primitive tagInt t.contents) else none

/-- One `GeneralSubtree`, in which a `minimum` of 0 is the `DEFAULT`. -/
def subtree? (excluded : Bool) (t : Tlv) : Option Subtree :=
  let components := if isUniversal Spec.Asn1.tagSequence t && t.constructed then
    gnElements t.contents else none
  match components.map (·.map (·.1)) with
  | some (base :: rest) =>
    let (minimum, rest) := optionalComponent (isTagged 0) rest
    let (maximum, rest) := optionalComponent (isTagged 1) rest
    let minimumOk := minimum.all fun m => (baseDistance? 0 m).isSome
    -- OpenSSL deviates from RFC 5280 §4.2.1.10 (X.690 §11.5): it accepts the `minimum` 0 encoded,
    -- as if absent.
    let minimum := minimum.filter fun m => baseDistance? 0 m != some 0
    let maximumOk := maximum.all fun m => (baseDistance? 1 m).isSome
    -- Unspecified in RFC 9598 §6, which requires CAs to use rfc822Name for email constraints;
    -- OpenSSL's choice: it rejects a subtree encoded as SmtpUTF8Mailbox.
    if rest = [] ∧ minimumOk ∧ maximumOk then
      (generalName? base).bind fun g =>
        if g.form = .smtpUtf8Mailbox then none
        else
          some { form := g.form, excluded, value := g.value,
                 minimumOrMaximum := minimum.isSome || maximum.isSome }
    else none
  | _ => none

/-- A `GeneralSubtree` at the front of `bs`, its components read as `GeneralName`s
(`generalNameBer`), as OpenSSL reads them. -/
def subtreeBer : List UInt8 → Option (Tlv × List UInt8) := readBerBy generalNameBer

/-- A `GeneralSubtrees`, under any tag, at the front of `bs`, its components read by
`subtreeBer`. -/
public def subtreesBer : List UInt8 → Option (Tlv × List UInt8) := readBerBy subtreeBer

/-- A `GeneralSubtrees`, under its IMPLICIT tag and of either form (as `generalNames?`). -/
public def subtrees? (excluded : Bool) (t : Tlv) : Option (List Subtree) :=
  -- OpenSSL deviates from RFC 5280 §4.2.1.10: it accepts an empty `GeneralSubtrees`.
  (elementsWith subtreeBer t.contents).bind (·.mapM (subtree? excluded ·.1))

end Spec.NameConstr
