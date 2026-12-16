module

public import ZMod
import all ZMod
import PrimeFieldCurves

/-!
# The integers modulo `n`: theorems and examples for `ZMod.lean`
-/

namespace Spec.ZMod

open Spec.PrimeField (PrimeModulus GF)

/-! ## Theorems -/

/-- For a prime `n`, `x⁻¹` is the inverse of `x ≠ 0`. -/
public theorem inv_mul_cancel {n : Nat} [h : PrimeModulus n] {x : ZMod n} (hx : x ≠ 0) :
    x⁻¹ * x = 1 := by
  have h2 := h.prime.two_le
  have hlt : x.val < n := Fin.isLt (n := n) x
  have hx' : ¬ n ∣ x.val := fun hd =>
    hx (Fin.ext (Nat.eq_zero_of_dvd_of_lt hd hlt |>.trans (Nat.zero_mod n).symm))
  apply Fin.ext
  show (Fin.npow (n := n) x (n - 2) * @id (Fin n) x).val = 1 % n
  rw [Fin.val_mul]
  show Nat.powMod x.val (n - 2) n * x.val % n = 1 % n
  rw [Nat.powMod_def, Nat.mod_mul_mod, ← Nat.pow_succ, show (n - 2).succ = n - 1 by omega,
    h.prime.fermat hx', Nat.mod_eq_of_lt (by omega : 1 < n)]

/-! ## `ZMod p` is theory/primefield's field `GF p` -/

/-- Both are `Fin p`. -/
public def toGF {p : Nat} (x : ZMod p) : GF p := x

section ToGF

variable {p : Nat}

public theorem toGF_inj {x y : ZMod p} : toGF x = toGF y ↔ x = y := Iff.rfl

variable [NeZero p]

@[simp] public theorem toGF_add (x y : ZMod p) : toGF (x + y) = toGF x + toGF y := by rfl
@[simp] public theorem toGF_sub (x y : ZMod p) : toGF (x - y) = toGF x - toGF y := by rfl
@[simp] public theorem toGF_mul (x y : ZMod p) : toGF (x * y) = toGF x * toGF y := by rfl
@[simp] public theorem toGF_pow (x : ZMod p) (k : Nat) : toGF (x ^ k) = toGF x ^ k := by rfl
@[simp] public theorem toGF_ofNat (k : Nat) :
    toGF (no_index (OfNat.ofNat k : ZMod p)) = (OfNat.ofNat k : GF p) := by rfl
@[simp] public theorem toGF_natCast (k : Nat) : toGF (k : ZMod p) = (k : GF p) := by rfl

/-- For a prime `p`, `/` is the division of the field `GF p`. -/
public theorem toGF_div [h : PrimeModulus p] (x : ZMod p) {y : ZMod p} (hy : y ≠ 0) :
    toGF (x / y) = toGF x / toGF y := by
  rw [Lean.Grind.Field.div_eq_mul_inv, Spec.PrimeField.GF.inv_eq_pow (fun h => hy (toGF_inj.1 h))]
  rfl

end ToGF

/-! ## Examples -/

example : (3 : ZMod 11)⁻¹ = 4 ∧ (1 : ZMod 17) / 2 = 9 ∧ (9 : ZMod 17) * 2 = 1
    ∧ (0 : ZMod 17)⁻¹ = 0 ∧ (20 : ZMod 17).val = 3 ∧ (-3 : ZMod 17) = 14 := by
  decide

end Spec.ZMod
