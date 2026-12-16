module

/-!
# Butterfly pairs in a number-theoretic transform

Sources: [FIPS 203 §4.3, Algorithms 9–10](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=35)
and [FIPS 204 §7.5, Algorithms 41–42](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=53).
-/

namespace Spec

/-- Each block pairs its first `len` coefficients with its last `len`. The butterfly for that
block returns the two updated coefficients in the same order. -/
public def butterflyLayer {α : Type} {n : Nat} (w : Vector α n) (blocks len : Nat)
    (size : blocks * (len + len) = n) (butterfly : Nat → α → α → α × α) : Vector α n :=
  let result := Vector.ofFn fun (b : Fin blocks) =>
    let start := b.val * (len + len)
    have bound : start + (len + len) ≤ n := by
      rw [← size, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ b.isLt
    let update := butterfly b.val
    let pairs := Vector.ofFn fun (j : Fin len) =>
      update (w[start + j.val]'(by omega)) (w[start + j.val + len]'(by omega))
    pairs.map Prod.fst ++ pairs.map Prod.snd
  result.flatten.cast size

end Spec
