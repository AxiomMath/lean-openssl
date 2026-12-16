module

public import CeilDiv
import all CeilDiv

/-!
# Ceiling division: theorems and examples for `CeilDiv.lean`
-/

namespace Spec

open Notation

/-! ## Theorems -/

/-- `⌈a / b⌉` is the smallest `n` with `a ≤ n * b`. -/
public theorem ceilDiv_le_iff {a b n : Nat} (hb : 0 < b) : ⌈a / b⌉ ≤ n ↔ a ≤ n * b := by
  unfold ceilDiv
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
  omega

/-- `⌈a / b⌉` blocks of `b` cover `a`. -/
public theorem le_ceilDiv_mul (a b : Nat) (hb : 0 < b) : a ≤ ⌈a / b⌉ * b :=
  (ceilDiv_le_iff hb).1 (Nat.le_refl _)

/-! ## Examples -/

-- The examples of NIST SP 800-90A Rev. 1 §5, with `5.3` as `53 / 10`.
example : ⌈5 / 1⌉ = 5 ∧ ⌈53 / 10⌉ = 6 := by decide

example : ⌈0 / 16⌉ = 0 ∧ ⌈32 / 16⌉ = 2 ∧ ⌈33 / 16⌉ = 3 := by decide

end Spec
