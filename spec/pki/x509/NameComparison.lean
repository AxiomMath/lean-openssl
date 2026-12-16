module

-- `decide` in the examples unfolds `String.toUTF8` and `List.splitOn`, which core does not expose
-- to a module.
import all Init.Data.String.Defs
import all Init.Data.List.SplitOn.Basic
public import X509
import all X509

/-!
# Comparing names

Sources: [RFC 5280 §7.1](https://www.rfc-editor.org/rfc/rfc5280#section-7.1), and
[§7.3](https://www.rfc-editor.org/rfc/rfc5280#section-7.3) as updated by
[RFC 9549 §2.4](https://www.rfc-editor.org/rfc/rfc9549#section-2.4) for `domainComponent`
([RFC 4519 §2.4](https://www.rfc-editor.org/rfc/rfc4519#section-2.4)):
- `mapCharacter`, `insignificantSpaceHandling`, `prepare`:
  [RFC 4518 §2.2](https://www.rfc-editor.org/rfc/rfc4518#section-2.2),
  [§2.6.1](https://www.rfc-editor.org/rfc/rfc4518#section-2.6.1) and
  [§2](https://www.rfc-editor.org/rfc/rfc4518#section-2)
- `rdnKey`: the order of a SET OF of [X.690 §11.6](https://www.itu.int/rec/T-REC-X.690-202102-I/en) (spec/encoding/asn1)

OpenSSL deviates from RFC 5280 §7.1: it preserves non-ASCII characters during comparison.
RFC 4518 §§2.2–2.4 require mapping, Unicode normalization and checks for prohibited characters.
-/

namespace Spec.X509

open Spec.Asn1 (Tlv tagSet tagUtf8 sortLex oidTlv)

/-- U+0009 to U+000D become SPACE, and `A` to `Z` are case folded. -/
def mapCharacter (c : Char) : Char :=
  if 0x09 ≤ c.toNat ∧ c.toNat ≤ 0x0D then ' '
  -- OpenSSL deviates from RFC 4518 §2.2: it keeps the other control characters.
  else c.toLower

/-- One SPACE before and after the words and two between them; two SPACEs without words. -/
def insignificantSpaceHandling (cs : List Char) : List Char :=
  ' ' :: [' ', ' '].intercalate ((cs.splitOn ' ').filter (!·.isEmpty)) ++ [' ']

def prepare (cs : List Char) : List Char := insignificantSpaceHandling (cs.map mapCharacter)

/-- The encoding an attribute is compared by, or `none` for a string that does not transcode. -/
def comparisonValue (a : AttributeTypeAndValue) : Option (List UInt8) :=
  match a.value with
  | .primitive n contents =>
    -- OpenSSL deviates from RFC 5280 §7.1 and §7.3: it prepares an IA5String of every attribute,
    -- also a domainComponent.
    if stringTypes.contains n then
      (transcode n contents).map fun cs =>
        (Tlv.primitive tagUtf8 ((prepare cs).flatMap String.utf8EncodeChar)).encode
    else some a.value.encode
  | .encoded octets => some octets

/-- The attributes of the RDN with their comparison values, as a SET OF (X.690 §11.6). -/
def rdnKey (r : RelativeDistinguishedName) : Option (List UInt8) :=
  (r.mapM fun a => (comparisonValue a).map fun v =>
    (Tlv.mk .universal true Spec.Asn1.tagSequence ((oidTlv a.type).encode ++ v)).encode).map
      fun components => (Tlv.mk .universal true tagSet (sortLex components).flatten).encode

/-- The keys of the RDNs, one after the other. -/
-- OpenSSL deviates from RFC 5280 §7.1: it leaves out the RDNs without attributes.
public def nameKey (n : Name) : Option (List UInt8) :=
  ((n.rdnSequence.filter (!·.isEmpty)).mapM rdnKey).map List.flatten

public def namesMatch (a b : Name) : Bool :=
  match nameKey a, nameKey b with
  | some x, some y => x == y
  | _, _ => false

end Spec.X509
