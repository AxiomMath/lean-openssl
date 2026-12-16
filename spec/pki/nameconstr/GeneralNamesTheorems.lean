module

public import GeneralNames
import all GeneralNames
import all NameConstr
import all X509
import all Asn1
import all Ber

/-!
# Reading `GeneralName`s: examples for `GeneralNames.lean`
-/

namespace Spec.NameConstr

open Spec.Asn1 (Tlv)

/-! ## Examples -/

-- A dNSName with an octet above 0x7F; an x400Address whose contents are not read; an `otherName`
-- whose `ANY` is a SEQUENCE that is not read, or a BIT STRING with 8 unused bits, which fails.
example :
    generalName? ⟨.context, false, 2, [0xE9]⟩ = some { form := .dns, value := [0xE9] } ∧
      generalName? ⟨.context, true, 3, [0xFF, 0xFF]⟩ = some { form := .x400Address, value := [] } ∧
      generalName? ⟨.context, true, 0, [0x06, 0x03, 0x2A, 0x03, 0x04, 0xA0, 0x04, 0x30, 0x02, 0xFF,
        0xFF]⟩ = some { form := .other, value := [0x2A, 0x03, 0x04] } ∧
      generalName? ⟨.context, true, 0, [0x06, 0x03, 0x2A, 0x03, 0x04, 0xA0, 0x03, 0x03, 0x01,
        0x08]⟩ = none := by
  decide +kernel

end Spec.NameConstr
