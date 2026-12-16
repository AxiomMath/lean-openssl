module

public import Padding
import all Padding

/-!
# Zero padding: theorems and examples for `Padding.lean`
-/

namespace Spec

/-! ## Theorems -/

/-- The padded input is a whole number of blocks. -/
public theorem length_append_zeroPad_mod {α : Type} {k : Nat} (hk : 0 < k) (zero : α) (x : List α) :
    (x ++ zeroPad k zero x).length % k = 0 := by
  simp only [zeroPad, List.length_append, List.length_replicate]
  have hlt := Nat.mod_lt x.length hk
  have hdiv := Nat.div_add_mod x.length k
  generalize x.length / k = q at hdiv
  generalize x.length % k = r at hlt hdiv
  rw [← hdiv]
  by_cases h : r = 0
  · subst h
    simp [Nat.mul_mod_right]
  · rw [Nat.mod_eq_of_lt (by omega : k - r < k), Nat.add_assoc, Nat.add_sub_cancel' (by omega),
      ← Nat.mul_succ, Nat.mul_mod_right]

/-! ## Examples -/

example : zeroPad 16 (0 : UInt8) [] = [] ∧ zeroPad 16 (0 : UInt8) (List.replicate 16 1) = []
    ∧ zeroPad 16 (0 : UInt8) (List.replicate 17 1) = List.replicate 15 0
    ∧ zeroPad 6 false [true, true, false, true, false, true, true, false]
      = [false, false, false, false] := by
  decide

end Spec
