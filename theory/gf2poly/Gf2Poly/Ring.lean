module

@[expose] public section

/-!
# Binary polynomials as natural numbers: the ring `F₂[x]`

A binary polynomial is the natural number whose bit `i` is the coefficient of `xⁱ`, as in
spec/curves/binary. Addition is `^^^`, and the product `clmul` is spec/curves/binary's, word for word. This
file proves that `(Nat, ^^^, clmul)` is a commutative ring, and that degrees (`Nat.log2`) add
under `clmul`.
-/

namespace Spec.Gf2Poly

/-- The number of bits of `n`, as spec/base's `bits`. -/
def bits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- The product of two binary polynomials, as spec/curves/binary's `clmul`. -/
def clmul (u v : Nat) : Nat :=
  (List.range (bits v)).foldl (fun w i => if v.testBit i then w ^^^ (u <<< i) else w) 0

/-! ## Bits -/

theorem lt_two_pow_bits (n : Nat) : n < 2 ^ bits n := by
  unfold bits
  split
  · subst_vars; decide
  · exact Nat.lt_log2_self

theorem testBit_of_bits_le {n i : Nat} (h : bits n ≤ i) : n.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (lt_two_pow_bits n) (Nat.pow_le_pow_right (by omega) h))

theorem shiftLeft_xor (a b n : Nat) : (a ^^^ b) <<< n = a <<< n ^^^ b <<< n := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_xor]
  cases decide (i ≥ n) <;> simp

theorem two_pow_shiftLeft (n k : Nat) : 2 ^ n <<< k = 2 ^ (n + k) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]

theorem xor_two_pow_log2_lt {n : Nat} (h : n ≠ 0) : n ^^^ 2 ^ n.log2 < 2 ^ n.log2 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases Nat.lt_or_eq_of_le hi with hi | hi
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right
      (by omega) hi))]
    simp; omega
  · subst hi; rw [Nat.testBit_log2 h]; simp

theorem log2_lt_of_lt {n k : Nat} (h : n < 2 ^ k) (hn : n ≠ 0) : n.log2 < k :=
  (Nat.log2_lt hn).2 h

theorem lt_of_log2_lt {n k : Nat} (h : n.log2 < k) : n < 2 ^ k :=
  Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) h)

/-- `r + xᵏ`, for `r` of degree below `k`, has degree `k`. -/
theorem log2_xor_two_pow {r k : Nat} (h : r < 2 ^ k) : (r ^^^ 2 ^ k).log2 = k := by
  have hb : (r ^^^ 2 ^ k).testBit k = true := by
    rw [Nat.testBit_xor, Nat.testBit_lt_two_pow h, Nat.testBit_two_pow]; simp
  have hne : r ^^^ 2 ^ k ≠ 0 := by intro h0; rw [h0] at hb; simp at hb
  have hlt : r ^^^ 2 ^ k < 2 ^ (k + 1) :=
    Nat.xor_lt_two_pow (Nat.lt_trans h (Nat.pow_lt_pow_right (by omega) (by omega)))
      (Nat.pow_lt_pow_right (by omega) (by omega))
  have h1 := log2_lt_of_lt hlt hne
  have h2 : k ≤ (r ^^^ 2 ^ k).log2 := by
    apply Classical.byContradiction; intro h3
    have := Nat.testBit_lt_two_pow (lt_of_log2_lt (show (r ^^^ 2 ^ k).log2 < k by omega))
    rw [hb] at this; simp at this
  omega

theorem xor_two_pow_ne_zero {r k : Nat} (h : r < 2 ^ k) : r ^^^ 2 ^ k ≠ 0 := by
  intro h0
  have hb : (r ^^^ 2 ^ k).testBit k = true := by
    rw [Nat.testBit_xor, Nat.testBit_lt_two_pow h, Nat.testBit_two_pow]; simp
  rw [h0] at hb; simp at hb

/-- Induction on binary polynomials: from `0`, adding a term `xⁿ` above the degree. -/
theorem xor_induction {P : Nat → Prop} (zero : P 0)
    (step : ∀ v n, v < 2 ^ n → P v → P (v ^^^ 2 ^ n)) : ∀ v, P v := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    by_cases hv : v = 0
    · subst hv; exact zero
    · have hw := xor_two_pow_log2_lt hv
      have := step _ _ hw (ih _ (Nat.lt_of_lt_of_le hw (Nat.log2_self_le hv)))
      rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this

/-! ## The product -/

/-- The first `n` steps of `clmul u v`. -/
def clmulUpto (u v n : Nat) : Nat :=
  (List.range n).foldl (fun w i => if v.testBit i then w ^^^ (u <<< i) else w) 0

theorem clmulUpto_succ (u v n : Nat) :
    clmulUpto u v (n + 1) = clmulUpto u v n ^^^ (if v.testBit n then u <<< n else 0) := by
  unfold clmulUpto
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  split <;> simp

theorem clmulUpto_eq {u v N : Nat} (h : bits v ≤ N) : clmulUpto u v N = clmul u v := by
  induction N with
  | zero =>
    have : bits v = 0 := by omega
    unfold clmul; rw [this]; rfl
  | succ N ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · rw [clmulUpto_succ, ih (by omega), testBit_of_bits_le (by omega)]; simp
    · rw [← h]; rfl

theorem ite_xor (b c : Bool) (x : Nat) :
    (if (b ^^ c) = true then x else 0) = (if b then x else 0) ^^^ (if c then x else 0) := by
  cases b <;> cases c <;> simp [Nat.xor_self]

theorem clmulUpto_xor (u v w n : Nat) :
    clmulUpto u (v ^^^ w) n = clmulUpto u v n ^^^ clmulUpto u w n := by
  induction n with
  | zero => simp [clmulUpto]
  | succ n ih =>
    rw [clmulUpto_succ, clmulUpto_succ, clmulUpto_succ, ih, Nat.testBit_xor, ite_xor]
    ac_rfl

@[simp] theorem clmul_zero (u : Nat) : clmul u 0 = 0 := rfl

theorem clmul_xor (u v w : Nat) : clmul u (v ^^^ w) = clmul u v ^^^ clmul u w := by
  have h := clmulUpto_xor u v w (bits (v ^^^ w) + bits v + bits w)
  rwa [clmulUpto_eq (by omega), clmulUpto_eq (by omega), clmulUpto_eq (by omega)] at h

theorem clmulUpto_two_pow_of_le (u : Nat) {n k : Nat} (h : k ≤ n) : clmulUpto u (2 ^ n) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clmulUpto_succ, ih (by omega), Nat.testBit_two_pow]
    simp; omega

theorem clmul_two_pow (u n : Nat) : clmul u (2 ^ n) = u <<< n := by
  have hb : bits (2 ^ n) = n + 1 := by
    unfold bits; simp [Nat.log2_two_pow]
  rw [← clmulUpto_eq (Nat.le_of_eq hb), clmulUpto_succ, clmulUpto_two_pow_of_le u (Nat.le_refl n),
    Nat.testBit_two_pow]
  simp

@[simp] theorem clmul_one (u : Nat) : clmul u 1 = u := by
  have := clmul_two_pow u 0; simpa using this

@[simp] theorem zero_clmul (v : Nat) : clmul 0 v = 0 := by
  induction v using xor_induction with
  | zero => rfl
  | step v n _ ih => rw [clmul_xor, ih, clmul_two_pow, Nat.zero_shiftLeft]; rfl

theorem xor_clmul (u u' v : Nat) : clmul (u ^^^ u') v = clmul u v ^^^ clmul u' v := by
  induction v using xor_induction with
  | zero => simp
  | step v n _ ih =>
    rw [clmul_xor, clmul_xor, clmul_xor, ih, clmul_two_pow, clmul_two_pow, clmul_two_pow,
      shiftLeft_xor]
    ac_rfl

theorem clmul_shiftLeft (u v k : Nat) : clmul u (v <<< k) = clmul u v <<< k := by
  induction v using xor_induction with
  | zero => simp [Nat.zero_shiftLeft]
  | step v n _ ih =>
    rw [shiftLeft_xor, clmul_xor, clmul_xor, ih, two_pow_shiftLeft, clmul_two_pow, clmul_two_pow,
      shiftLeft_xor, Nat.shiftLeft_add]

theorem two_pow_clmul (n v : Nat) : clmul (2 ^ n) v = v <<< n := by
  induction v using xor_induction with
  | zero => simp [Nat.zero_shiftLeft]
  | step v k _ ih =>
    rw [clmul_xor, ih, clmul_two_pow, two_pow_shiftLeft, shiftLeft_xor, two_pow_shiftLeft,
      Nat.add_comm]

theorem clmul_comm (u v : Nat) : clmul u v = clmul v u := by
  induction v using xor_induction with
  | zero => simp
  | step v n _ ih => rw [clmul_xor, xor_clmul, ih, clmul_two_pow, two_pow_clmul]

@[simp] theorem one_clmul (u : Nat) : clmul 1 u = u := by rw [clmul_comm, clmul_one]

theorem shiftLeft_clmul (u v k : Nat) : clmul (u <<< k) v = clmul u v <<< k := by
  rw [clmul_comm, clmul_shiftLeft, clmul_comm]

theorem clmul_assoc (a b c : Nat) : clmul (clmul a b) c = clmul a (clmul b c) := by
  induction c using xor_induction with
  | zero => simp
  | step c n _ ih =>
    rw [clmul_xor, clmul_xor, clmul_xor, ih, clmul_two_pow, clmul_two_pow, clmul_shiftLeft]

theorem clmul_left_comm (a b c : Nat) : clmul a (clmul b c) = clmul b (clmul a c) := by
  rw [← clmul_assoc, clmul_comm a b, clmul_assoc]

/-! ## Degrees -/

/-- `deg u < a` and `deg v ≤ b` give `deg (u v) < a + b`. -/
theorem clmul_lt {u v a b : Nat} (hu : u < 2 ^ a) (hv : v < 2 ^ (b + 1)) :
    clmul u v < 2 ^ (a + b) := by
  revert hv
  induction v using xor_induction with
  | zero => intro; simp; exact Nat.two_pow_pos _
  | step v n hvn ih =>
    intro hv
    have hn : n ≤ b := by
      have := Nat.ge_two_pow_of_testBit (show (v ^^^ 2 ^ n).testBit n = true by
        rw [Nat.testBit_xor, Nat.testBit_lt_two_pow hvn, Nat.testBit_two_pow]; simp)
      have := Nat.lt_of_le_of_lt this hv
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by omega)).1 this)
    rw [clmul_xor, clmul_two_pow]
    apply Nat.xor_lt_two_pow
    · exact ih (Nat.lt_of_lt_of_le hvn (Nat.pow_le_pow_right (by omega) (by omega)))
    · rw [Nat.shiftLeft_eq]
      calc u * 2 ^ n < 2 ^ a * 2 ^ n := Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos n)
        _ = 2 ^ (a + n) := (Nat.pow_add 2 a n).symm
        _ ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)

theorem clmul_lt' {u v a b : Nat} (hu : u < 2 ^ a) (hv : v < 2 ^ b) :
    clmul u v < 2 ^ (a + b) :=
  Nat.lt_of_lt_of_le (clmul_lt hu (Nat.lt_trans hv (Nat.pow_lt_pow_right (by omega) (by omega))))
    (Nat.le_refl _)

/-- Degrees add: `deg (u v) = deg u + deg v`, and `u v ≠ 0`, for `u, v ≠ 0`. -/
theorem log2_clmul {u v : Nat} (hu : u ≠ 0) (hv : v ≠ 0) :
    (clmul u v).log2 = u.log2 + v.log2 ∧ clmul u v ≠ 0 := by
  have hu' := xor_two_pow_log2_lt hu
  have hv' := xor_two_pow_log2_lt hv
  have eu : u = (u ^^^ 2 ^ u.log2) ^^^ 2 ^ u.log2 := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have ev : v = (v ^^^ 2 ^ v.log2) ^^^ 2 ^ v.log2 := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  generalize u ^^^ 2 ^ u.log2 = u' at hu' eu
  generalize v ^^^ 2 ^ v.log2 = v' at hv' ev
  generalize u.log2 = du at hu' eu
  generalize v.log2 = dv at hv' ev
  subst eu ev
  have e : clmul (u' ^^^ 2 ^ du) (v' ^^^ 2 ^ dv) =
      (clmul u' v' ^^^ clmul u' (2 ^ dv) ^^^ clmul (2 ^ du) v') ^^^ 2 ^ (du + dv) := by
    rw [xor_clmul, clmul_xor, clmul_xor, clmul_two_pow (2 ^ du), two_pow_shiftLeft]
    ac_rfl
  have hr : clmul u' v' ^^^ clmul u' (2 ^ dv) ^^^ clmul (2 ^ du) v' < 2 ^ (du + dv) := by
    refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (clmul_lt' hu' hv') ?_) ?_
    · rw [clmul_two_pow, Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hu' (Nat.two_pow_pos dv)
    · rw [two_pow_clmul, Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2 ^ du)]
      exact Nat.mul_lt_mul_of_pos_right hv' (Nat.two_pow_pos du)
  rw [e]
  exact ⟨log2_xor_two_pow hr, xor_two_pow_ne_zero hr⟩

theorem clmul_ne_zero {u v : Nat} (hu : u ≠ 0) (hv : v ≠ 0) : clmul u v ≠ 0 :=
  (log2_clmul hu hv).2

theorem clmul_eq_zero {u v : Nat} (h : clmul u v = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · exact .inl hu
  · by_cases hv : v = 0
    · exact .inr hv
    · exact absurd h (clmul_ne_zero hu hv)

end Spec.Gf2Poly
