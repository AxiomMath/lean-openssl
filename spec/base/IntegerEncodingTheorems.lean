module

public import IntegerEncoding
public import EndianTheorems
import all Endian
import all IntegerEncoding
import all Block

/-!
# The integer conversions: theorems and examples for `IntegerEncoding.lean`
-/

namespace Spec.Modarith

/-! ## Theorems -/

/-- `I2OSP (x, xLen)` is the octet string of length `xLen` whose `OS2IP` is `x`. -/
public theorem i2osp_eq_some_iff (x xLen : Nat) (X : List UInt8) :
    i2osp x xLen = some X ↔ X.length = xLen ∧ os2ip X = x := by
  constructor
  · intro h
    unfold i2osp at h
    split at h
    · cases h
      exact ⟨Spec.Endian.length_beFixedBytes _ _, Spec.Endian.beValue_beFixedBytes _ _⟩
    · cases h
  · rintro ⟨rfl, rfl⟩
    have hlt : os2ip X < 256 ^ X.length := Spec.Endian.beValue_lt X
    simp only [i2osp, hlt, ↓reduceDIte]
    exact congrArg some (Spec.Endian.beFixedBytes_beValue X)

/-- `I2OSP` fails only with "integer too large". -/
public theorem i2osp_eq_none_iff (x xLen : Nat) : i2osp x xLen = none ↔ 256 ^ xLen ≤ x := by
  unfold i2osp
  split
  · next h => simp only [reduceCtorEq, false_iff, Nat.not_le]; exact h
  · next h => simp only [true_iff]; exact Nat.le_of_not_lt h

/-- `bits n` is the least `k` with `n < 2 ^ k`. -/
public theorem bits_le_iff (n k : Nat) : bits n ≤ k ↔ n < 2 ^ k := by
  unfold bits
  split
  · next h => subst h; exact ⟨fun _ => Nat.two_pow_pos k, fun _ => Nat.zero_le k⟩
  · next h => rw [← Nat.log2_lt h]; omega

/-- The output of `I2OSP (x, xLen)` has `xLen` octets. -/
public theorem length_i2osp {x k : Nat} {c : List UInt8} (h : i2osp x k = some c) : c.length = k :=
  ((i2osp_eq_some_iff x k c).1 h).1

/-- `OS2IP` reads back the output of `I2OSP`. -/
public theorem os2ip_i2osp {x k : Nat} {c : List UInt8} (h : i2osp x k = some c) : os2ip c = x :=
  ((i2osp_eq_some_iff x k c).1 h).2

/-- `I2OSP (x, xLen)` succeeds for `x < 256 ^ xLen`. -/
public theorem i2osp_isSome_of_lt {x k : Nat} (h : x < 256 ^ k) : (i2osp x k).isSome := by
  cases hc : i2osp x k with
  | none => exact absurd h (Nat.not_lt.2 ((i2osp_eq_none_iff x k).1 hc))
  | some _ => rfl

/-! ## Examples -/

example : bits 0 = 0 ∧ bits 1 = 1 ∧ bits 255 = 8 ∧ bits 256 = 9 ∧ bits 65537 = 17 := by
  decide
example : bits (2 ^ 2048 - 1) = 2048 := by decide +kernel

-- The first octet is the most significant.
example : I2OSP(0x010203, 4) = some [0x00, 0x01, 0x02, 0x03]
    ∧ OS2IP([0x01, 0x02, 0x03]) = 0x010203 := by decide

-- The length is an argument, and leading zero octets add nothing.
example : i2osp 1 1 = some [0x01] ∧ i2osp 1 2 = some [0x00, 0x01]
    ∧ os2ip [0x01] = 1 ∧ os2ip [0x00, 0x01] = 1 := by decide

-- "integer too large", and the empty octet string.
example : i2osp 65535 2 = some [0xFF, 0xFF] ∧ i2osp 65536 2 = none ∧ i2osp 1 0 = none
    ∧ i2osp 0 0 = some [] ∧ os2ip [] = 0 := by decide

end Spec.Modarith
