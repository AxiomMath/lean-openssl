module

public import PrimeField
public import EcGroupWeierstrass

@[expose] public section

/-!
# Elliptic-curve primality certificates (Atkin–Morain)

A step of an ECPP certificate for `N` names a curve `y² = x³ + ax + b` and a point `Q = (x, y)` on
it modulo `N` (`b` is read off `Q`), and a prime `q` with `(q − 1)² > 4N`. The kernel computes
`[q]Q` modulo `N` with affine double-and-add (`mulN`), and checks that it is `O` and that each
denominator was a unit modulo `N`: then, for every prime `p ∣ N`, the same computation is one in
the group `E(GF p)` (`mulN_sound`), so `Q` has order `q` there. The points `[i]Q`, `i < q`, are
distinct, and `E(GF p)` has at most `2p + 1` points (`O`, and two for each `x`), so `q ≤ 2p + 1`.
For `p² ≤ N` that contradicts `(q − 1)² > 4N`; so `N` has no prime factor below `√N`
(`IsPrime.of_ecpp`). The trivial bound replaces Hasse's, at the price of `q > 2√N + 1` instead of
`q > (N^{1/4} + 1)²`, which the steps of an Atkin–Morain certificate meet with room to spare.

The inverses are found by the extended Euclidean algorithm (`invCand`) and checked
(`a · u ≡ 1 mod N`), so only the check needs a proof.
-/

set_option autoImplicit false

namespace Spec.Ecpp

open Spec.PrimeField Spec.EcGroup Spec.EcGroup.Weierstrass

/-! ## Arithmetic modulo `N` -/

/-- `x − y` modulo `N`. -/
def subN (N x y : Nat) : Nat := (x + N - y % N) % N

/-- The extended Euclidean algorithm on `(r0, r1)`, keeping `s_i` with `r_i ≡ s_i a`; a candidate
inverse, correct or not. -/
def invAux (N : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, s0, _ => s0
  | fuel + 1, r0, r1, s0, s1 =>
    if r1 = 0 then s0 else invAux N fuel r1 (r0 % r1) s1 (subN N s0 (r0 / r1 * s1))

/-- A candidate for `a⁻¹` modulo `N` (`N < 2^1024`, so 1500 Euclid steps are enough). -/
def invCand (N a : Nat) : Nat := invAux N 1500 N (a % N) 0 1

/-- `a⁻¹` modulo `N`, if the candidate is one. -/
def invN (N a : Nat) : Option Nat :=
  let u := invCand N a
  if a * u % N = 1 then some u else none

/-- A point modulo `N`: `none` is `O`. -/
abbrev Pt := Option (Nat × Nat)

/-- The sum along a line of slope `l`, as `lineAdd`. -/
def lineAddN (N l x1 y1 x2 : Nat) : Nat × Nat :=
  let x3 := subN N (subN N (l * l % N) x1) x2
  (x3, subN N (l * subN N x1 x3 % N) y1)

/-- The chord-and-tangent rule modulo `N`, for a curve with coefficient `a`; `none` when a
denominator is not a unit, or when `x1 = x2` with `y1 ≠ ±y2`. -/
def addN (N a : Nat) : Pt → Pt → Option Pt
  | none, Q => some Q
  | some P, none => some (some P)
  | some (x1, y1), some (x2, y2) =>
    if x1 % N = x2 % N then
      if y1 % N = y2 % N then
        (invN N (2 * y1)).map fun u =>
          some (lineAddN N ((3 * x1 * x1 + a) * u % N) x1 y1 x1)
      else if (y1 + y2) % N = 0 then some none else none
    else
      (invN N (subN N x2 x1)).map fun u =>
        some (lineAddN N (subN N y2 y1 * u % N) x1 y1 x2)

/-- `[k]P` modulo `N` by double-and-add, `fuel` bounding the bits of `k`. -/
def mulN (N a : Nat) : Nat → Nat → Pt → Option Pt
  | 0, k, _ => if k = 0 then some none else none
  | fuel + 1, k, P =>
    if k = 0 then some none
    else match addN N a P P with
      | none => none
      | some P2 => match mulN N a fuel (k / 2) P2 with
        | none => none
        | some R => if k % 2 = 1 then addN N a R P else some R

/-- The curve's `b`, read off the point `(x, y)`. -/
def curveB (N a x y : Nat) : Nat := subN N (y * y % N) ((x * x % N * x + a * x) % N)

/-- One ECPP step: `N` is prime if `q` is (`IsPrime.of_ecpp`). -/
def ecppCheck (N q a x y : Nat) : Bool :=
  let b := curveB N a x y
  2 ≤ N && Nat.gcd N 6 == 1 && 4 * N < (q - 1) * (q - 1)
    && Nat.gcd ((4 * (a * a * a) + 27 * (b * b)) % N) N == 1
    && mulN N a 1100 q (some (x, y)) == some none

/-! ## Modulo `N` is modulo `p`, for `p ∣ N` -/

section Sound

open Lean.Grind (Semiring)

variable {N p : Nat} [PrimeModulus p]

/-- A point modulo `N` as a point over `GF p`. -/
def lift (p : Nat) [NeZero p] : Pt → Point (GF p)
  | none => .zero
  | some (x, y) => .aff (x : GF p) (y : GF p)

theorem cast_mod (hpN : p ∣ N) (n : Nat) : ((n % N : Nat) : GF p) = (n : GF p) :=
  GF.natCast_eq_natCast_iff.mpr (Nat.mod_mod_of_dvd n hpN)

theorem cast_N (hpN : p ∣ N) : ((N : Nat) : GF p) = 0 := by
  rw [← Semiring.natCast_zero, GF.natCast_eq_natCast_iff, Nat.zero_mod]
  exact Nat.mod_eq_zero_of_dvd hpN

theorem cast_subN (hpN : p ∣ N) (hN : 0 < N) (x y : Nat) :
    ((subN N x y : Nat) : GF p) = (x : GF p) - (y : GF p) := by
  have hlt := Nat.mod_lt y hN
  rw [subN, cast_mod hpN, show x + N - y % N = x + (N - y % N) by omega, Semiring.natCast_add]
  have h : ((N - y % N : Nat) : GF p) + (y : GF p) = 0 := by
    rw [← cast_mod hpN y, ← Semiring.natCast_add, show N - y % N + y % N = N by omega, cast_N hpN]
  grind

theorem cast_mul_mod (hpN : p ∣ N) (x y : Nat) :
    ((x * y % N : Nat) : GF p) = (x : GF p) * (y : GF p) := by
  rw [cast_mod hpN, Semiring.natCast_mul]

theorem cast_two : ((2 : Nat) : GF p) = 2 := (Semiring.ofNat_eq_natCast 2).symm

theorem cast_three : ((3 : Nat) : GF p) = 3 := (Semiring.ofNat_eq_natCast 3).symm

theorem invN_sound (hpN : p ∣ N) {a u : Nat} (h : invN N a = some u) :
    (a : GF p) * (u : GF p) = 1 := by
  simp only [invN] at h
  split at h
  · rename_i h1; cases h
    rw [← Semiring.natCast_mul, ← cast_mod hpN, h1, Semiring.natCast_one]
  · cases h

theorem ne_zero_of_mul_eq_one {x u : GF p} (h : x * u = 1) : x ≠ 0 := by
  intro h0; rw [h0, Semiring.zero_mul] at h; exact GF.zero_ne_one' h

theorem div_eq_of_inv {n x u : GF p} (h : x * u = 1) : n / x = n * u :=
  div_eq_of_mul_eq (ne_zero_of_mul_eq_one h) (by
    rw [Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm u, h, Semiring.mul_one])

theorem lift_lineAddN (hpN : p ∣ N) (hN : 0 < N) (l x1 y1 x2 : Nat) :
    lift p (some (lineAddN N l x1 y1 x2)) = lineAdd (l : GF p) x1 y1 x2 := by
  simp only [lineAddN, lift, lineAdd, cast_subN hpN hN, cast_mul_mod hpN]

theorem cast_eq_of_mod_eq (hpN : p ∣ N) {x y : Nat} (h : x % N = y % N) : (x : GF p) = y := by
  rw [← cast_mod hpN x, h, cast_mod hpN]

variable [WeierstrassCurve (GF p)]

/-- A sum computed modulo `N` is the sum in `E(GF p)`. -/
theorem addN_sound (hpN : p ∣ N) (hN : 0 < N) {a : Nat}
    (ha : WeierstrassCurve.a = (a : GF p)) :
    ∀ {P Q R : Pt}, addN N a P Q = some R → lift p R = add (lift p P) (lift p Q)
  | none, Q, R, h => by simp only [addN, Option.some.injEq] at h; subst h; simp [lift]
  | some (x, y), none, R, h => by
    simp only [addN, Option.some.injEq] at h; subst h; simp [lift]
  | some (x1, y1), some (x2, y2), R, h => by
    simp only [addN] at h
    by_cases hx : x1 % N = x2 % N
    · have ex := cast_eq_of_mod_eq (p := p) hpN hx
      simp only [hx, ↓reduceIte] at h
      by_cases hy : y1 % N = y2 % N
      · have ey := cast_eq_of_mod_eq (p := p) hpN hy
        simp only [hy, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨u, hu, rfl⟩ := h
        have hu' := invN_sound hpN hu
        rw [Semiring.natCast_mul, cast_two] at hu'
        have hy0 : (y1 : GF p) ≠ 0 := fun h0 => by
          rw [h0, Semiring.mul_zero, Semiring.zero_mul] at hu'; exact GF.zero_ne_one' hu'
        rw [lift_lineAddN hpN hN]
        simp only [lift]
        rw [← ex, ← ey, add_self, dbl_of_ne hy0, cast_mul_mod hpN,
          div_eq_of_inv hu', ha]
        congr 1
        simp only [Semiring.natCast_add, Semiring.natCast_mul, cast_three]
      · simp only [hy, ↓reduceIte] at h
        split at h
        · rename_i hs
          simp only [Option.some.injEq] at h; subst h
          have es : (y1 : GF p) + y2 = 0 := by
            rw [← Semiring.natCast_add, ← cast_mod hpN, hs, Semiring.natCast_zero]
          simp only [lift, add, ← ex, ↓reduceIte]
          split
          · rename_i e
            have : (y1 : GF p) = 0 := eq_zero_of_eq_neg (by grind)
            simp [dbl, this]
          · rfl
        · cases h
    · simp only [hx, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h
      have hu' := invN_sound hpN hu
      rw [cast_subN hpN hN] at hu'
      have hne : (x1 : GF p) ≠ x2 := fun e =>
        ne_zero_of_mul_eq_one hu' (by rw [e]; grind)
      rw [lift_lineAddN hpN hN]
      simp only [lift]
      rw [add_aff_of_ne hne, cast_mul_mod hpN, cast_subN hpN hN,
        div_eq_of_inv hu']

/-- A multiple computed modulo `N` is the multiple in `E(GF p)`. -/
theorem mulN_sound (hpN : p ∣ N) (hN : 0 < N) {a : Nat}
    (ha : WeierstrassCurve.a = (a : GF p)) :
    ∀ (fuel k : Nat) {P R : Pt}, OnCurve (lift p P) → mulN N a fuel k P = some R →
      lift p R = smul k (lift p P)
  | 0, k, P, R, _, h => by
    simp only [mulN] at h
    split at h
    · rename_i hk; subst hk; cases h; rfl
    · cases h
  | fuel + 1, k, P, R, hP, h => by
    simp only [mulN] at h
    split at h
    · rename_i hk; subst hk; cases h; rfl
    rename_i hk
    split at h
    · cases h
    rename_i P2 hP2
    split at h
    · cases h
    rename_i R' hR'
    have e2 : lift p P2 = smul 2 (lift p P) := by
      rw [addN_sound hpN hN ha hP2, smul_two, add_self_eq_dbl]
    have eR' := mulN_sound hpN hN ha fuel (k / 2) (e2 ▸ onCurve_smul 2 hP) hR'
    rw [e2, ← smul_mul _ _ hP] at eR'
    split at h
    · rename_i hodd
      rw [addN_sound hpN hN ha h, eR', ← smul_succ]
      congr 1; omega
    · cases h; rw [eR']; congr 1; omega

end Sound

/-! ## A point of prime order `q` gives `q` distinct points -/

section Order

variable {K : Type} [Lean.Grind.Field K] [WeierstrassCurve K] [DecidableEq K]

theorem smul_gcd_eq_zero {P : Point K} (hP : OnCurve P) (a b : Nat)
    (ha : smul a P = .zero) (hb : smul b P = .zero) : smul (Nat.gcd a b) P = .zero := by
  induction a, b using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left]; exact hb
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    exact ih (by rw [← smul_mod_of_smul_eq_zero hP ha]; exact hb) ha

/-- `[i]Q ≠ [j]Q` for `i < j < q`, when `Q ≠ O` has prime order `q`. -/
theorem smul_ne_of_lt {Q : Point K} (hQ : OnCurve Q) (h0 : Q ≠ .zero) {q : Nat} (hq : IsPrime q)
    (hqQ : smul q Q = .zero) {i j : Nat} (hij : i < j) (hj : j < q) : smul i Q ≠ smul j Q := by
  intro e
  have hd : smul (j - i) Q = .zero := by
    have hs : smul j Q = add (smul (j - i) Q) (smul i Q) := by
      rw [← smul_add _ _ hQ, show j - i + i = j by omega]
    apply Eq.symm
    apply add_right_cancel (P := .zero) (R := smul i Q) trivial (onCurve_smul _ hQ) (onCurve_smul _ hQ)
    rw [zero_add, ← hs, e]
  have hg := smul_gcd_eq_zero hQ _ _ hd hqQ
  rcases hq.2 _ (Nat.gcd_dvd_right (j - i) q) with h1 | h1
  · rw [h1, smul_one] at hg; exact h0 hg
  · have := Nat.le_of_dvd (by omega) (h1 ▸ Nat.gcd_dvd_left (j - i) q); omega

end Order

/-! ## `E(GF p)` has at most `2p + 1` points -/

section Count

variable {p : Nat} [PrimeModulus p] [WeierstrassCurve (GF p)]

/-- Points coded injectively below `2p + 1`: `O ↦ 2p`, `(x, y) ↦ 2x + [y is the larger root]`. -/
def code (P : Point (GF p)) : Nat :=
  match P with
  | .zero => 2 * p
  | .aff x y => 2 * x.val + if y.val ≤ (-y).val then 0 else 1

theorem code_lt (P : Point (GF p)) : code P < 2 * p + 1 := by
  cases P with
  | zero => simp only [code]; omega
  | aff x y => have := GF.val_lt x; simp only [code]; split <;> omega

theorem code_inj {P P' : Point (GF p)} (hP : OnCurve P) (hP' : OnCurve P')
    (h : code P = code P') : P = P' := by
  cases P with
  | zero =>
    cases P' with
    | zero => rfl
    | aff x y => have := GF.val_lt x; simp only [code] at h; split at h <;> omega
  | aff x y =>
    cases P' with
    | zero => have := GF.val_lt x; simp only [code] at h; split at h <;> omega
    | aff x' y' =>
      simp only [code] at h
      have hx : x = x' := GF.ext (by split at h <;> split at h <;> omega)
      subst hx
      rcases y_eq_or_eq_neg hP hP' with hy | hy
      · rw [hy]
      · subst hy
        have hnn : -(-y') = y' := by grind
        rw [hnn] at h
        have hv : (-y').val = y'.val := by split at h <;> split at h <;> omega
        have : -y' = y' := GF.ext hv
        rw [this]

/-- A point `Q ≠ O` of prime order `q` over `GF p`: `q ≤ 2p + 1`. -/
theorem le_of_order {Q : Point (GF p)} (hQ : OnCurve Q) (h0 : Q ≠ .zero) {q : Nat}
    (hq : IsPrime q) (hqQ : smul q Q = .zero) : q ≤ 2 * p + 1 := by
  have hnd : ((List.range q).map fun i => code (smul i Q)).Nodup := by
    apply List.Pairwise.map _ _ (List.Pairwise.and_mem.mp List.pairwise_lt_range)
    intro i j ⟨hi, hj, hij⟩ e
    rw [List.mem_range] at hj
    exact smul_ne_of_lt hQ h0 hq hqQ hij hj
      (code_inj (onCurve_smul _ hQ) (onCurve_smul _ hQ) e)
  have := hnd.length_le_of_subset (l₂ := List.range (2 * p + 1)) (fun c hc => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mpr (code_lt _))
  simpa using this

end Count

/-! ## The ECPP step -/

theorem cast_eq_zero {p : Nat} [PrimeModulus p] {n : Nat} (h : ((n : Nat) : GF p) = 0) : p ∣ n := by
  rw [← Lean.Grind.Semiring.natCast_zero, GF.natCast_eq_natCast_iff, Nat.zero_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

/-- **ECPP**: `N` is prime if `q` is and `ecppCheck N q a x y`. -/
theorem IsPrime.of_ecpp (N q a x y : Nat) (hq : IsPrime q) (h : ecppCheck N q a x y = true) :
    IsPrime N := by
  simp only [ecppCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hN2, h6⟩, hq4⟩, hdisc⟩, hmul⟩ := h
  apply Classical.byContradiction
  intro hnp
  obtain ⟨p, hp, hpN, hpp⟩ := exists_small_prime_dvd N hN2 hnp
  haveI : PrimeModulus p := ⟨hp⟩
  have hN : 0 < N := by omega
  have hp2 := hp.two_le
  have hcop : ∀ {n : Nat}, p ∣ n → Nat.gcd n N = 1 → False := fun hn hg => by
    have := Nat.le_of_dvd (by omega) (hg ▸ Nat.dvd_gcd hn hpN); omega
  have h6' : ∀ {n : Nat}, n ∣ 6 → ((n : Nat) : GF p) ≠ 0 := fun hn e => by
    have := Nat.le_of_dvd Nat.one_pos (h6 ▸ Nat.dvd_gcd hpN (Nat.dvd_trans (cast_eq_zero e) hn))
    omega
  have two : (2 : GF p) ≠ 0 := cast_two (p := p) ▸ h6' (by decide)
  have three : (3 : GF p) ≠ 0 := cast_three (p := p) ▸ h6' (by decide)
  have hd : 4 * ((a : GF p) * a * a) + 27 * ((curveB N a x y : GF p) * curveB N a x y) ≠ 0 := by
    intro e
    apply hcop _ hdisc
    apply cast_eq_zero
    rw [cast_mod hpN]
    have c4 : ((4 : Nat) : GF p) = 4 := (Lean.Grind.Semiring.ofNat_eq_natCast 4).symm
    have c27 : ((27 : Nat) : GF p) = 27 := (Lean.Grind.Semiring.ofNat_eq_natCast 27).symm
    simp only [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_mul, c4, c27]
    exact e
  letI : WeierstrassCurve (GF p) := ⟨a, curveB N a x y, two, three, hd⟩
  have hon : OnCurve (lift p (some (x, y))) := by
    show (y : GF p) * y = x * x * x + (a : GF p) * x + (curveB N a x y : GF p)
    have hb : (curveB N a x y : GF p) = y * y - (x * x * x + a * x) := by
      simp only [curveB, cast_subN hpN hN, cast_mod hpN, Lean.Grind.Semiring.natCast_add,
        Lean.Grind.Semiring.natCast_mul]
    rw [hb]; grind
  have hQ := mulN_sound hpN hN rfl 1100 q hon hmul
  have hle := le_of_order hon (by simp [lift]) hq hQ.symm
  have h1 : (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 * p) * (2 * p) = 4 * (p * p) := by
    rw [Nat.mul_mul_mul_comm]
  have h3 : 4 * (p * p) ≤ 4 * N := Nat.mul_le_mul_left 4 hpp
  omega

end Spec.Ecpp
