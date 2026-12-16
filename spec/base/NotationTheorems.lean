module

public import Notation
import all Notation

/-!
# The standards' notation for operations on words: theorems and examples for `Notation.lean`
-/

namespace Spec.Notation

/-! ## Examples -/

example : ((0xF0 : UInt8) ⊕ 0xFF) = 0x0F ∧ (SHR^4 (0xABCD : UInt32)) = 0x0ABC
    ∧ (ROTR^4 (0x12345678 : UInt32)) = 0x81234567 ∧ (ROTL^4 (0x12345678 : UInt32)) = 0x23456781
    ∧ (ROTR^8 (0x0123456789ABCDEF : UInt64)) = 0xEF0123456789ABCD
    ∧ (ROTL^63 (1 : UInt64)) = 0x8000000000000000 := by decide

-- Bernstein §2.
example : ((0xc0a8787e : UInt32) ⋘ 5) = 0x150f0fd8
    ∧ ((0x12345678 : UInt32) ⋙ 4) = ROTR^4 (0x12345678 : UInt32)
    ∧ ((0xF0 : UInt32) ⊕ 0x0F ⋙ 4) = 0xF00000F0 := by decide

example : ([1, 2] : List UInt8) ‖ [3] = [1, 2, 3] := by decide

example : (Id.run do
    let mut x : UInt32 := 0x12345678
    let mut y : UInt32 := 1
    x += y; y ⊕= x; x ⋘= 4
    return (x, y)) = (0x23456791, 0x12345678) := by decide

-- The sum type keeps its `⊕`.
example : Nat ⊕ Bool := .inr true

end Spec.Notation
