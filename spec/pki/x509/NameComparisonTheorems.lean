module

public import NameComparison
import all NameComparison
import all X509
import all Asn1
import all Init.Data.String.Defs
import all Init.Data.List.SplitOn.Basic

/-!
# Comparing names: examples for `NameComparison.lean`
-/

namespace Spec.X509

open Spec.Asn1 (tagUtf8 tagPrintable tagBmp tagTeletex tagIa5)

/-! ## Examples -/

def cn (t : OpenValue) : AttributeTypeAndValue := ⟨[2, 5, 4, 3], t⟩

def utf8String (s : String) : OpenValue := .primitive tagUtf8 s.toUTF8.toList

def printableString (s : String) : OpenValue := .primitive tagPrintable s.toUTF8.toList

-- Case, the type of string, and the white space around and between words do not count; the
-- attributes of an RDN may come in any order, the RDNs of a name may not.
example :
    let o : AttributeTypeAndValue := ⟨[2, 5, 4, 10], utf8String "o"⟩
    namesMatch ⟨[[cn (printableString "Example CA")]]⟩ ⟨[[cn (utf8String " example   ca\t")]]⟩ ∧
      !namesMatch ⟨[[cn (utf8String "Example CA")]]⟩ ⟨[[cn (utf8String "ExampleCA")]]⟩ ∧
      prepare "  Example  CA ".toList = " example  ca ".toList ∧ prepare [] = "  ".toList ∧
      namesMatch ⟨[[cn (utf8String "a"), o]]⟩ ⟨[[o, cn (utf8String "a")]]⟩ ∧
      !namesMatch ⟨[[cn (utf8String "a")], [o]]⟩ ⟨[[o], [cn (utf8String "a")]]⟩ := by
  decide +kernel

-- OpenSSL's choices and deviations: control characters count, a PrintableString, TeletexString or
-- IA5String is read as Latin-1 and prepared for every attribute. A UTF8String that is not UTF-8
-- matches no name, not even itself.
example :
    let email (t : OpenValue) : AttributeTypeAndValue := ⟨[1, 2, 840, 113549, 1, 9, 1], t⟩
    let bad : Name := ⟨[[cn (.primitive tagUtf8 [0xC0, 0x80])]]⟩
    !namesMatch ⟨[[cn (utf8String "a\x01b")]]⟩ ⟨[[cn (utf8String "ab")]]⟩ ∧
      namesMatch ⟨[[cn (.primitive tagBmp [0x00, 0x41])]]⟩ ⟨[[cn (utf8String "a")]]⟩ ∧
      namesMatch ⟨[[cn (.primitive tagTeletex [0xE9])]]⟩ ⟨[[cn (utf8String "é")]]⟩ ∧
      namesMatch ⟨[[cn (printableString "a@b")]]⟩ ⟨[[cn (utf8String "A@B")]]⟩ ∧
      namesMatch ⟨[[email (.primitive tagIa5 "A  B".toUTF8.toList)]]⟩
        ⟨[[email (utf8String "a b ")]]⟩ ∧
      !namesMatch bad bad := by
  decide +kernel

end Spec.X509
