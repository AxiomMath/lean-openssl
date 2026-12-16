module

public import Endian

/-!
# Integer conversions

Sources:
- `bits`: the length in bits in
  [RFC 8017 §8.1.1](https://www.rfc-editor.org/rfc/rfc8017#section-8.1.1), step 1 (written for
  the modulus)
- `bits2int`: [RFC 6979 §2.3.2](https://www.rfc-editor.org/rfc/rfc6979#section-2.3.2), also `z` of
  [FIPS 186-4 §4.7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-4.pdf#page=29) step 2
- `os2ip`: [RFC 8017 §4.2](https://www.rfc-editor.org/rfc/rfc8017#section-4.2)
- `i2osp`: [RFC 8017 §4.1](https://www.rfc-editor.org/rfc/rfc8017#section-4.1)
-/

namespace Spec.Modarith

/-- `a mod n` is `a % n`. -/
scoped infixl:70 " mod " => HMod.hMod

public def bits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

public def os2ip (X : List UInt8) : Nat := Spec.Endian.beValue X

/-- The leftmost `qlen` bits in big-endian order, or the whole input when it is shorter. -/
@[expose] public def bits2int (qlen : Nat) (bytes : List UInt8) : Nat :=
  os2ip bytes / 2 ^ (8 * bytes.length - qlen)

public def i2osp (x xLen : Nat) : Option (List UInt8) :=
  if h : x < 256 ^ xLen then some (Spec.Endian.beFixedBytes xLen ⟨x, h⟩) else none

scoped notation "OS2IP" "(" X ")" => os2ip X
scoped notation "I2OSP" "(" x ", " xLen ")" => i2osp x xLen

end Spec.Modarith
