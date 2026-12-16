module

public import EcGroupEdwards

@[expose] public section

/-!
# The x-only Montgomery ladder, read through the Edwards group

RFC 7748 §5's ladder sees only a u-coordinate, so its result is stated in the Edwards group,
through RFC 7748 §4.1's map `u = (1 + y) / (1 - y)`. The Edwards law is complete, so no
Montgomery group law is needed.
-/

namespace Spec.EcGroup.Mont

open Lean.Grind
open Edwards

variable {K : Type} [Field K] [EdwardsCurve K]

open EdwardsCurve (d)

/-! ## Facts about the curve -/

/-- `d ≠ -1`, since `-1` is a square and `d` is not. -/
theorem one_add_d_ne_zero : (1 : K) + d ≠ 0 := by
  intro h
  apply EdwardsCurve.d_nonsquare (K := K) EdwardsCurve.i
  have := EdwardsCurve.i_mul_i (K := K)
  grind

/-- A curve point with `y = ±1` has `x = 0`. -/
theorem x_eq_zero_of_y_sq (P : Point K) (h : P.y * P.y = 1) : P.x = 0 := by
  have c := P.on_curve
  have h1 := one_add_d_ne_zero (K := K)
  have : (P.x * P.x) * (1 + d) = 0 := by grind
  rcases Field.of_mul_eq_zero this with h2 | h2
  · rcases Field.of_mul_eq_zero h2 with h3 | h3 <;> exact h3
  · exact absurd h2 h1

/-- `1 + d y^2 ≠ 0`: else `d = (i/y)^2` would be a square. -/
theorem one_add_d_y_sq_ne_zero (P : Point K) : 1 + d * (P.y * P.y) ≠ 0 := by
  intro h
  by_cases hy : P.y = 0
  · rw [hy] at h; grind
  · apply EdwardsCurve.d_nonsquare (K := K) (EdwardsCurve.i / P.y)
    have := EdwardsCurve.i_mul_i (K := K)
    have hinv := Field.mul_inv_cancel hy
    rw [Field.div_eq_mul_inv]
    generalize P.y⁻¹ = w at hinv
    grind

/-! ## Projective u-coordinates, doubling and differential addition -/

/-- `(X : Z)` is the projective u-coordinate of `P`: a non-zero multiple of `(1 + y : 1 - y)`. -/
def URep (X Z : K) (P : Point K) : Prop :=
  ∃ l : K, l ≠ 0 ∧ X = l * (1 + P.y) ∧ Z = l * (1 - P.y)

/-- §5's doubling, as the loop body computes it on `(x_2 : z_2)`. -/
def xDbl (a24 X Z : K) : K × K :=
  let A := X + Z
  let AA := A * A
  let B := X - Z
  let BB := B * B
  let E := AA - BB
  (AA * BB, E * (AA + a24 * E))

/-- A representative from the cross-multiplied equation `X (1 - y) = Z (1 + y)`
and `(X, Z) ≠ (0, 0)`. -/
theorem rep_of_cross {X Z : K} {P : Point K} (h : X * (1 - P.y) = Z * (1 + P.y))
    (hne : ¬ (X = 0 ∧ Z = 0)) : URep X Z P := by
  have h2 := EdwardsCurve.two_ne_zero (K := K)
  have hXZ : X + Z ≠ 0 := by
    intro hs
    apply hne
    have : (2 : K) * X = 0 := by grind
    rcases Field.of_mul_eq_zero this with h3 | h3
    · exact absurd h3 h2
    · grind
  refine ⟨(X + Z) * 2⁻¹, ?_, ?_, ?_⟩
  · exact mul_ne_zero' hXZ (fun h0 => by
      have := Field.mul_inv_cancel h2; rw [h0] at this; grind)
  · have := Field.mul_inv_cancel h2
    generalize (2 : K)⁻¹ = w at this ⊢
    grind
  · have := Field.mul_inv_cancel h2
    generalize (2 : K)⁻¹ = w at this ⊢
    grind

/-- The doubling identity, with denominators cleared. -/
theorem dbl_key (a24 l x y : K) (ha : a24 * (1 + d) = -d)
    (c : -(x * x) + y * y = 1 + d * (x * x) * (y * y)) :
    (1 + d) * ((l*(1+y) + l*(1-y)) * (l*(1+y) + l*(1-y))
        * ((l*(1+y) - l*(1-y)) * (l*(1+y) - l*(1-y)))
      * ((1 - d * x * x * y * y) - (y * y + x * x))
    - ((l*(1+y) + l*(1-y)) * (l*(1+y) + l*(1-y)) - (l*(1+y) - l*(1-y)) * (l*(1+y) - l*(1-y)))
      * ((l*(1+y) + l*(1-y)) * (l*(1+y) + l*(1-y))
        + a24 * ((l*(1+y) + l*(1-y)) * (l*(1+y) + l*(1-y))
          - (l*(1+y) - l*(1-y)) * (l*(1+y) - l*(1-y))))
      * ((1 - d * x * x * y * y) + (y * y + x * x))) = 0 := by
  grind

/-- `xDbl` computes `[2]P` for every point (Costello–Smith, *Montgomery curves and their
arithmetic*, §4). -/
theorem urep_dbl {a24 : K} (ha : a24 * (1 + d) = -d) {X Z : K} {P : Point K} (h : URep X Z P) :
    URep (xDbl a24 X Z).1 (xDbl a24 X Z).2 (add P P) := by
  obtain ⟨l, hl, rfl, rfl⟩ := h
  have h1d := one_add_d_ne_zero (K := K)
  have h2 := EdwardsCurve.two_ne_zero (K := K)
  have c := P.on_curve
  apply rep_of_cross
  · have hden := (denoms_ne_zero P P).2
    have hy' : (add P P).y * (1 - d * P.x * P.x * P.y * P.y) = P.y * P.y + P.x * P.x :=
      div_mul_cancel' hden
    have key := dbl_key a24 l P.x P.y ha c
    simp only [xDbl]
    generalize (add P P).y = y' at hy' ⊢
    apply eq_of_sub_mul_eq_zero (mul_ne_zero' hden h1d)
    grind
  · simp only [xDbl]
    intro ⟨hx, hz⟩
    have hx' : (2 * l) * (2 * l) * ((2 * l * P.y) * (2 * l * P.y)) = 0 := by grind
    have hl2 : 2 * l ≠ 0 := mul_ne_zero' h2 hl
    have hy : P.y = 0 := by
      rcases Field.of_mul_eq_zero hx' with h3 | h3
      · exact absurd h3 (mul_ne_zero' hl2 hl2)
      · rcases Field.of_mul_eq_zero h3 with h4 | h4 <;>
        · rcases Field.of_mul_eq_zero h4 with h5 | h5
          · exact absurd h5 hl2
          · exact h5
    rw [hy] at hz
    have hz' : ((2 * l) * (2 * l)) * ((2 * l) * (2 * l)) * (1 + a24) = 0 := by grind
    rcases Field.of_mul_eq_zero hz' with h3 | h3
    · exact absurd h3 (mul_ne_zero' (mul_ne_zero' hl2 hl2) (mul_ne_zero' hl2 hl2))
    · have : a24 = -1 := by grind
      rw [this] at ha
      grind

omit [EdwardsCurve K] in
/-- The differential-addition identity, with denominators cleared. -/
theorem add_key (d xp yp xq yq : K)
    (cp : -(xp * xp) + yp * yp = 1 + d * (xp * xp) * (yp * yp))
    (cq : -(xq * xq) + yq * yq = 1 + d * (xq * xq) * (yq * yq)) :
    (1 + d * (yp * yp)) * (1 + d * (yq * yq)) *
      ((yp + yq) * (yp + yq) * ((1 - d * xp * xq * yp * yq) - (yp * yq + xp * xq))
          * ((1 + d * xp * xq * yp * yq) - (yp * yq - xp * xq))
        - (yq - yp) * (yq - yp) * ((1 + d * xp * xq * yp * yq) + (yp * yq - xp * xq))
          * ((1 - d * xp * xq * yp * yq) + (yp * yq + xp * xq))) = 0 := by
  grind

/-- §5's differential addition, as the loop body computes it on `(x_2 : z_2)`, `(x_3 : z_3)`
and `x_1`. -/
def xAdd (x1 X2 Z2 X3 Z3 : K) : K × K :=
  let A := X2 + Z2
  let B := X2 - Z2
  let C := X3 + Z3
  let D := X3 - Z3
  let DA := D * A
  let CB := C * B
  ((DA + CB) * (DA + CB), x1 * ((DA - CB) * (DA - CB)))

omit [EdwardsCurve K] in
theorem one_sub_mul_of {a b c : K} (h : a * b = c) : (1 - a) * b = b - c := by
  rw [← h]; grind

omit [EdwardsCurve K] in
theorem one_add_mul_of {a b c : K} (h : a * b = c) : (1 + a) * b = b + c := by
  rw [← h]; grind

omit [EdwardsCurve K] in
theorem mul_right_comm' (a b c : K) : a * b * c = a * c * b := by grind

/-- The `y` of `P - Q`, denominator cleared. -/
theorem neg_y_add (P Q : Point K) :
    (add P (neg Q)).y * (1 + d * P.x * Q.x * P.y * Q.y) = P.y * Q.y - P.x * Q.x ∧
    1 + d * P.x * Q.x * P.y * Q.y ≠ 0 := by
  have hDm := (denoms_ne_zero P (neg Q)).2
  have := div_mul_cancel' (a := P.y * (neg Q).y + P.x * (neg Q).x) hDm
  simp only [neg] at this hDm
  rw [show 1 - d * P.x * -Q.x * P.y * Q.y = 1 + d * P.x * Q.x * P.y * Q.y by grind] at this hDm
  refine ⟨?_, hDm⟩
  rw [add_y]
  simp only [neg]
  rw [show 1 - d * P.x * -Q.x * P.y * Q.y = 1 + d * P.x * Q.x * P.y * Q.y by grind]
  rw [show P.y * Q.y + P.x * -Q.x = P.y * Q.y - P.x * Q.x by grind] at this ⊢
  exact this

/-- `xAdd` computes `P + Q` from the u-coordinate of `P - Q`, which in the ladder is the input
point (Costello–Smith §4). -/
theorem urep_add {x1 X2 Z2 X3 Z3 : K} {P Q : Point K} (h2 : URep X2 Z2 P) (h3 : URep X3 Z3 Q)
    (hx1 : x1 * (1 - (add P (neg Q)).y) = 1 + (add P (neg Q)).y)
    (hD1 : (add P (neg Q)).y ≠ 1) (hD2 : (add P (neg Q)).y ≠ -1) :
    URep (xAdd x1 X2 Z2 X3 Z3).1 (xAdd x1 X2 Z2 X3 Z3).2 (add P Q) := by
  obtain ⟨l, hl, rfl, rfl⟩ := h2
  obtain ⟨m, hm, rfl, rfl⟩ := h3
  have h2 := EdwardsCurve.two_ne_zero (K := K)
  have cp := P.on_curve
  have cq := Q.on_curve
  obtain ⟨hyD, hDp⟩ := neg_y_add P Q
  have hSm := (denoms_ne_zero P Q).2
  have hyS : (add P Q).y * (1 - d * P.x * Q.x * P.y * Q.y) = P.y * Q.y + P.x * Q.x :=
    div_mul_cancel' hSm
  have key := add_key d P.x P.y Q.x Q.y cp cq
  have hPp := one_add_d_y_sq_ne_zero P
  have hPq := one_add_d_y_sq_ne_zero Q
  have h1D : 1 - (add P (neg Q)).y ≠ 0 := fun h => hD1 (by grind)
  have hsum : (m * (1 + Q.y) - m * (1 - Q.y)) * (l * (1 + P.y) + l * (1 - P.y)) +
      (m * (1 + Q.y) + m * (1 - Q.y)) * (l * (1 + P.y) - l * (1 - P.y))
      = 4 * (l * m) * (P.y + Q.y) := by grind
  have hdif : (m * (1 + Q.y) - m * (1 - Q.y)) * (l * (1 + P.y) + l * (1 - P.y)) -
      (m * (1 + Q.y) + m * (1 - Q.y)) * (l * (1 + P.y) - l * (1 - P.y))
      = 4 * (l * m) * (Q.y - P.y) := by grind
  apply rep_of_cross
  · simp only [xAdd]
    rw [hsum, hdif]
    generalize (add P (neg Q)).y = yD at hyD hx1 h1D hD1 hD2
    generalize (add P Q).y = yS at hyS
    apply eq_of_sub_mul_eq_zero (mul_ne_zero' (mul_ne_zero' (mul_ne_zero' hSm hDp) h1D)
      (mul_ne_zero' hPp hPq))
    have e1 : (1 - yS) * (1 - d * P.x * Q.x * P.y * Q.y)
        = (1 - d * P.x * Q.x * P.y * Q.y) - (P.y * Q.y + P.x * Q.x) := one_sub_mul_of hyS
    have e2 : (1 + yS) * (1 - d * P.x * Q.x * P.y * Q.y)
        = (1 - d * P.x * Q.x * P.y * Q.y) + (P.y * Q.y + P.x * Q.x) := one_add_mul_of hyS
    have e3 : (1 - yD) * (1 + d * P.x * Q.x * P.y * Q.y)
        = (1 + d * P.x * Q.x * P.y * Q.y) - (P.y * Q.y - P.x * Q.x) := one_sub_mul_of hyD
    have e4 : x1 * (1 - yD) * (1 + d * P.x * Q.x * P.y * Q.y)
        = (1 + d * P.x * Q.x * P.y * Q.y) + (P.y * Q.y - P.x * Q.x) := by
      rw [hx1]; exact one_add_mul_of hyD
    generalize hDS : 1 - d * P.x * Q.x * P.y * Q.y = DS at e1 e2 key
    generalize hDD : 1 + d * P.x * Q.x * P.y * Q.y = DD at e3 e4 key
    generalize hnS : P.y * Q.y + P.x * Q.x = nS at e1 e2 key
    generalize hnD : P.y * Q.y - P.x * Q.x = nD at e3 e4 key
    have hT : (4 * (l * m) * (P.y + Q.y) * (4 * (l * m) * (P.y + Q.y)) * (1 - yS) -
        x1 * (4 * (l * m) * (Q.y - P.y) * (4 * (l * m) * (Q.y - P.y))) * (1 + yS)) *
        (DS * DD * (1 - yD) * ((1 + d * (P.y * P.y)) * (1 + d * (Q.y * Q.y))))
        = 16 * (l * m) * (l * m) * ((1 + d * (P.y * P.y)) * (1 + d * (Q.y * Q.y))) *
          ((P.y + Q.y) * (P.y + Q.y) * ((1 - yS) * DS) * ((1 - yD) * DD)
            - (Q.y - P.y) * (Q.y - P.y) * ((1 + yS) * DS) * (x1 * (1 - yD) * DD)) := by
      grind
    rw [hT, e1, e2, e3, e4]
    rw [mul_right_comm' ((Q.y - P.y) * (Q.y - P.y)) (DD + nD) (DS + nS)] at key
    rw [Semiring.mul_assoc, key, Semiring.mul_zero]
  · simp only [xAdd]
    rw [hsum, hdif]
    intro ⟨hX, hZ⟩
    have h4 : 4 * (l * m) ≠ 0 :=
      mul_ne_zero' (by have := mul_ne_zero' h2 h2; grind) (mul_ne_zero' hl hm)
    have hs : P.y + Q.y = 0 := by
      rcases Field.of_mul_eq_zero hX with h5 | h5 <;>
      · rcases Field.of_mul_eq_zero h5 with h6 | h6
        · exact absurd h6 h4
        · exact h6
    rcases Field.of_mul_eq_zero hZ with h5 | h5
    · apply hD2; rw [h5] at hx1; grind
    · have hd : Q.y - P.y = 0 := by
        rcases Field.of_mul_eq_zero h5 with h6 | h6 <;>
        · rcases Field.of_mul_eq_zero h6 with h7 | h7
          · exact absurd h7 h4
          · exact h7
      have hp0 : P.y = 0 := by
        have : (2 : K) * P.y = 0 := by grind
        rcases Field.of_mul_eq_zero this with h7 | h7
        · exact absurd h7 h2
        · exact h7
      have hq0 : Q.y = 0 := by grind
      rw [hp0] at hyD cp; rw [hq0] at hyD cq
      have hyD' : (add P (neg Q)).y = -(P.x * Q.x) := by grind
      have hsq : (add P (neg Q)).y * (add P (neg Q)).y = 1 := by
        rw [hyD']; grind
      have : ((add P (neg Q)).y - 1) * ((add P (neg Q)).y + 1) = 0 := by grind
      rcases Field.of_mul_eq_zero this with h7 | h7
      · exact hD1 (by grind)
      · exact hD2 (by grind)

/-! ## The ladder over `K`

`lstep` is spec/key-exchange/x25519's `ladderStep` over any field. -/

/-- The five values §5's loop carries: `x_2, z_2, x_3, z_3, swap`. -/
structure LState (K : Type) where
  x2 : K
  z2 : K
  x3 : K
  z3 : K
  swap : Nat

/-- §5's `cswap`. -/
def cswapK (swap : Nat) (a b : K) : K × K := if swap == 1 then (b, a) else (a, b)

/-- One iteration of §5's loop for the bit `kt`. -/
def lstepBit (a24 x1 : K) (kt : Nat) (s : LState K) : LState K :=
  let sw := if s.swap == kt then 0 else 1
  let p23 := cswapK sw s.x2 s.x3
  let q23 := cswapK sw s.z2 s.z3
  let D := xDbl a24 p23.1 q23.1
  let S := xAdd x1 p23.1 q23.1 p23.2 q23.2
  ⟨D.1, D.2, S.1, S.2, kt⟩

/-- One iteration of §5's loop, at bit `t` of `k`. -/
def lstep (a24 x1 : K) (k t : Nat) (s : LState K) : LState K :=
  lstepBit a24 x1 (k / 2 ^ t % 2) s

/-- §5's loop, from bit `n - 1` down to bit `0`. -/
def lloop (a24 x1 : K) (k : Nat) : Nat → LState K → LState K
  | 0, s => s
  | t + 1, s => lloop a24 x1 k t (lstep a24 x1 k t s)

/-- §5's initial state. -/
def linit (x1 : K) : LState K := ⟨1, 0, x1, 1, 0⟩

/-- §5's ladder over `K`: `z_2⁻¹` is `0` at `0`, as `z_2^(p-2)` is in GF(p). -/
def lladder (a24 x1 : K) (k n : Nat) : K :=
  let s := lloop a24 x1 k n (linit x1)
  let p23 := cswapK s.swap s.x2 s.x3
  let q23 := cswapK s.swap s.z2 s.z3
  p23.1 * q23.1⁻¹

/-- The u-coordinate `(1 + y) / (1 - y)`, with `0` for the neutral point. -/
def uOf (P : Point K) : K := (1 + P.y) / (1 - P.y)

/-- The pair `(R0, R1)` the state stands for. -/
def r0 (s : LState K) : K × K := if s.swap = 1 then (s.x3, s.z3) else (s.x2, s.z2)
def r1 (s : LState K) : K × K := if s.swap = 1 then (s.x2, s.z2) else (s.x3, s.z3)

/-- The ladder invariant: the registers hold `[m]B` and `[m+1]B`. -/
def Inv (B : Point K) (m : Nat) (s : LState K) : Prop :=
  s.swap ≤ 1 ∧ URep (r0 s).1 (r0 s).2 (smul m B) ∧ URep (r1 s).1 (r1 s).2 (smul (m + 1) B)

/-- The difference of the ladder's two registers is the input point, up to sign. -/
theorem diff_left (P B : Point K) : add P (neg (add P B)) = neg B := by
  rw [neg_add, ← add_assoc, add_neg, zero_add]

theorem diff_right (P B : Point K) : add (add P B) (neg P) = B := by
  rw [add_comm (add P B), ← add_assoc, add_comm (neg P), add_neg, zero_add]

/-- One step keeps the invariant. -/
theorem lstepBit_inv {a24 x1 : K} (ha : a24 * (1 + d) = -d) {B : Point K}
    (hx1 : x1 * (1 - B.y) = 1 + B.y) (hB1 : B.y ≠ 1) (hB2 : B.y ≠ -1)
    {m : Nat} {kt : Nat} (hkt : kt < 2) {s : LState K} (h : Inv B m s) :
    Inv B (2 * m + kt) (lstepBit a24 x1 kt s) := by
  obtain ⟨hsw, h0, h1⟩ := h
  have hnb : (neg B).y = B.y := rfl
  have hdbl : ∀ j, add (smul j B) (smul j B) = smul (2 * j) B := fun j => by
    rw [← smul_add, Nat.two_mul]
  have hsum : add (smul m B) (smul (m + 1) B) = smul (2 * m + 1) B := by
    rw [← smul_add]; congr 1; omega
  have hsum' : add (smul (m + 1) B) (smul m B) = smul (2 * m + 1) B := by
    rw [add_comm, hsum]
  have hd1 : add (smul m B) (neg (smul (m + 1) B)) = neg B := by
    rw [smul_succ, diff_left]
  have hd2 : add (smul (m + 1) B) (neg (smul m B)) = B := by
    rw [smul_succ, diff_right]
  obtain ⟨x2, z2, x3, z3, sw⟩ := s
  simp only at hsw
  refine ⟨?_, ?_, ?_⟩
  · simp only [lstepBit]; omega
  all_goals
    rcases (by omega : kt = 0 ∨ kt = 1) with rfl | rfl <;>
    rcases (by omega : sw = 0 ∨ sw = 1) with rfl | rfl <;>
    simp [r0, r1, lstepBit, cswapK] at h0 h1 ⊢
  all_goals first
    | (rw [← hdbl]; exact urep_dbl ha h0)
    | (rw [← hdbl]; exact urep_dbl ha h1)
    | (rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, ← hdbl]; exact urep_dbl ha h1)
    | (rw [← hsum]; exact urep_add h0 h1 (by rw [hd1]; exact hx1) (by rw [hd1]; exact hB1)
        (by rw [hd1]; exact hB2))
    | (rw [← hsum']; exact urep_add h1 h0 (by rw [hd2]; exact hx1) (by rw [hd2]; exact hB1)
        (by rw [hd2]; exact hB2))

/-- The scalar's bits from `t` up, as a number: one more bit doubles and adds. -/
theorem bits_step (k t j : Nat) :
    k / 2 ^ t % 2 ^ (j + 1) = 2 * (k / 2 ^ (t + 1) % 2 ^ j) + k / 2 ^ t % 2 := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mod_mul, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-- The loop keeps the invariant. -/
theorem lloop_inv {a24 x1 : K} (ha : a24 * (1 + d) = -d) {B : Point K}
    (hx1 : x1 * (1 - B.y) = 1 + B.y) (hB1 : B.y ≠ 1) (hB2 : B.y ≠ -1) (k n : Nat) :
    ∀ t (s : LState K), t ≤ n → Inv B (k / 2 ^ t % 2 ^ (n - t)) s →
      Inv B (k % 2 ^ n) (lloop a24 x1 k t s)
  | 0, s, _, h => by simpa [lloop] using h
  | t + 1, s, ht, h => by
    simp only [lloop]
    apply lloop_inv ha hx1 hB1 hB2 k n t _ (by omega)
    have := lstepBit_inv ha hx1 hB1 hB2 (Nat.mod_lt (k / 2 ^ t) (by decide)) h
    rw [show n - t = (n - (t + 1)) + 1 by omega, bits_step]
    exact this

/-- `X * Z⁻¹` is the affine u-coordinate, and `0` for the neutral point. -/
theorem urep_mul_inv {X Z : K} {P : Point K} (h : URep X Z P) : X * Z⁻¹ = uOf P := by
  obtain ⟨l, hl, rfl, rfl⟩ := h
  simp only [uOf]
  rw [Field.div_eq_mul_inv]
  by_cases hb : 1 - P.y = 0
  · rw [hb, Semiring.mul_zero, Field.inv_zero, Semiring.mul_zero, Semiring.mul_zero]
  · have h1 := Field.mul_inv_cancel (mul_ne_zero' hl hb)
    have h2 := Field.mul_inv_cancel hb
    generalize (l * (1 - P.y))⁻¹ = w at h1 ⊢
    generalize (1 - P.y)⁻¹ = w' at h2 ⊢
    have : w = l⁻¹ * w' := by
      have h3 := Field.mul_inv_cancel hl
      grind
    have h3 := Field.mul_inv_cancel hl
    rw [this]
    grind

/-- `lladder_eq` away from `u = 0` and `u = ∞`. -/
theorem lladder_eq_of {a24 : K} (ha : a24 * (1 + d) = -d) {B : Point K}
    (hB1 : B.y ≠ 1) (hB2 : B.y ≠ -1) (k n : Nat) :
    lladder a24 (uOf B) k n = uOf (smul (k % 2 ^ n) B) := by
  have hb : 1 - B.y ≠ 0 := fun h => hB1 (by grind)
  have hx1 : uOf B * (1 - B.y) = 1 + B.y := div_mul_cancel' hb
  have hinit : Inv B (k / 2 ^ n % 2 ^ (n - n)) (linit (uOf B)) := by
    rw [Nat.sub_self, Nat.pow_zero, Nat.mod_one]
    refine ⟨Nat.zero_le 1, ?_, ?_⟩
    · show URep 1 0 (smul 0 B)
      rw [smul_zero_left]
      apply rep_of_cross
      · simp only [zero]; grind
      · intro ⟨h, _⟩; exact Field.zero_ne_one h.symm
    · show URep (uOf B) 1 (smul 1 B)
      rw [smul_one]
      apply rep_of_cross
      · rw [Semiring.one_mul]; exact hx1
      · intro ⟨_, h⟩; exact Field.zero_ne_one h.symm
  have h := lloop_inv ha hx1 hB1 hB2 k n n _ (Nat.le_refl n) hinit
  obtain ⟨hsw, h0, _⟩ := h
  simp only [lladder]
  generalize lloop a24 (uOf B) k n (linit (uOf B)) = s at hsw h0
  rw [← urep_mul_inv h0]
  rcases (by omega : s.swap = 0 ∨ s.swap = 1) with h | h <;> simp [cswapK, r0, h]

theorem uOf_eq_of {P : Point K} {n : K} (h1 : 1 - P.y ≠ 0) (h : n * (1 - P.y) = 1 + P.y) :
    uOf P = n := by
  unfold uOf
  rw [← h, Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel h1, Semiring.mul_one]

/-! ### The u-coordinate `0`: the neutral point and the point of order two -/

omit [EdwardsCurve K] in
/-- With `x_1 = 0`, one step leaves both `Z`s zero. -/
theorem lstepBit_zero (a24 : K) (kt : Nat) (s : LState K)
    (h : s.x2 * s.z2 = 0 ∧ s.x3 * s.z3 = 0) :
    (lstepBit a24 0 kt s).z2 = 0 ∧ (lstepBit a24 0 kt s).z3 = 0 := by
  have hdz : ∀ X Z : K, X * Z = 0 → (xDbl a24 X Z).2 = 0 := fun X Z hXZ => by
    simp only [xDbl]
    rw [show (X + Z) * (X + Z) - (X - Z) * (X - Z) = 4 * (X * Z) by grind, hXZ]
    grind
  constructor
  · simp only [lstepBit, cswapK]
    split <;> split <;> simp only <;> first | exact hdz _ _ h.1 | exact hdz _ _ h.2
  · simp only [lstepBit, xAdd]; grind

omit [EdwardsCurve K] in
/-- With `x_1 = 0`, after at least one step both `Z`s are zero. -/
theorem lloop_zero (a24 : K) (k : Nat) :
    ∀ t (s : LState K), 1 ≤ t → s.x2 * s.z2 = 0 ∧ s.x3 * s.z3 = 0 →
      (lloop a24 0 k t s).z2 = 0 ∧ (lloop a24 0 k t s).z3 = 0
  | 0, _, h, _ => absurd h (by decide)
  | 1, s, _, h => lstepBit_zero a24 _ s h
  | t + 2, s, _, h => by
    simp only [lloop]
    apply lloop_zero a24 k (t + 1) _ (by omega)
    have := lstepBit_zero a24 (k / 2 ^ (t + 1) % 2) s h
    simp only [lstep]
    rw [this.1, this.2]
    grind

omit [EdwardsCurve K] in
/-- The ladder on `u = 0` returns `0`. -/
theorem lladder_zero (a24 : K) (k n : Nat) (hn : 1 ≤ n) : lladder a24 0 k n = 0 := by
  simp only [lladder]
  have h := lloop_zero a24 k n (linit 0) hn (by simp only [linit]; grind)
  generalize lloop a24 0 k n (linit 0) = s at h
  simp only [cswapK]
  split <;> simp only <;> (first | rw [h.1] | rw [h.2]) <;> rw [Field.inv_zero, Semiring.mul_zero]

/-- `u = 0` for the neutral point and for `(0, -1)`. -/
theorem uOf_of_y_one {P : Point K} (h : P.y = 1 ∨ P.y = -1) : uOf P = 0 := by
  simp only [uOf]
  rw [Field.div_eq_mul_inv]
  rcases h with h | h <;> rw [h]
  · rw [show (1 : K) - 1 = 0 by grind, Field.inv_zero, Semiring.mul_zero]
  · rw [show (1 : K) + -1 = 0 by grind, Semiring.zero_mul]

/-- The multiples of a point with `y = ±1` have `y = ±1`. -/
theorem smul_y_one {P : Point K} (h : P.y = 1 ∨ P.y = -1) :
    ∀ j, (smul j P).y = 1 ∨ (smul j P).y = -1
  | 0 => Or.inl rfl
  | j + 1 => by
    have ih := smul_y_one h j
    have hx : (smul j P).x = 0 :=
      x_eq_zero_of_y_sq _ (by rcases ih with h' | h' <;> rw [h'] <;> grind)
    have hpx : P.x = 0 := x_eq_zero_of_y_sq _ (by rcases h with h' | h' <;> rw [h'] <;> grind)
    rw [smul_succ, add_y, hx, hpx]
    rw [show 1 - d * 0 * 0 * (smul j P).y * P.y = 1 by grind, Field.div_eq_mul_inv, Field.inv_one]
    rcases ih with h1 | h1 <;> rcases h with h2 | h2 <;> rw [h1, h2] <;> grind

/-- The x-only ladder computes the u-coordinate of `[k mod 2^n]P`, for every point `P`. -/
theorem lladder_eq {a24 : K} (ha : a24 * (1 + d) = -d) (P : Point K) (k n : Nat)
    (hn : 1 ≤ n) : lladder a24 (uOf P) k n = uOf (smul (k % 2 ^ n) P) := by
  by_cases h : P.y = 1 ∨ P.y = -1
  · rw [uOf_of_y_one h, uOf_of_y_one (smul_y_one h _), lladder_zero a24 k n hn]
  · exact lladder_eq_of ha (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h')) k n

/-! ## From the Montgomery curve to the Edwards curve -/

/-- Every point of the Montgomery curve `v^2 = u^3 + A u^2 + u` has an Edwards point with the
same u-coordinate, by RFC 7748 §4.1's map. -/
theorem exists_point_of_mont {A s u v : K} (hs : s * s = -(A + 2)) (hd : d * (A + 2) = 2 - A)
    (hA2 : ∀ t : K, t * t ≠ A - 2) (hA4 : ∀ t : K, t * t ≠ A * A - 4)
    (hv : v * v = u * u * u + A * u * u + u) : ∃ P : Point K, uOf P = u := by
  have h2 := EdwardsCurve.two_ne_zero (K := K)
  by_cases hv0 : v = 0
  · -- `v = 0` forces `u = 0`, since `A^2 - 4` is not a square
    have hu : u = 0 := by
      have h0 : u * (u * u + A * u + 1) = 0 := by rw [hv0] at hv; grind
      rcases Field.of_mul_eq_zero h0 with h | h
      · exact h
      · exact absurd (by grind : (2 * u + A) * (2 * u + A) = A * A - 4) (hA4 _)
    refine ⟨⟨0, -1, by grind⟩, ?_⟩
    rw [hu]
    apply uOf_eq_of
    · show (1 : K) - -1 ≠ 0
      intro h; exact h2 (by grind)
    · show (0 : K) * (1 - -1) = 1 + -1
      grind
  · have hu1 : u + 1 ≠ 0 := by
      intro h
      have : u = -1 := by grind
      rw [this] at hv
      exact hA2 v (by grind)
    have hvw := Field.mul_inv_cancel hv0
    have huz := Field.mul_inv_cancel hu1
    refine ⟨⟨s * u * v⁻¹, (u - 1) * (u + 1)⁻¹, ?_⟩, ?_⟩
    · generalize v⁻¹ = w at hvw
      generalize (u + 1)⁻¹ = z at huz
      have hne : (v * (u + 1)) * (v * (u + 1)) ≠ 0 :=
        mul_ne_zero' (mul_ne_zero' hv0 hu1) (mul_ne_zero' hv0 hu1)
      apply eq_of_sub_mul_eq_zero hne
      have hx : (s * u * w) * v = s * u := by
        rw [Semiring.mul_assoc, CommSemiring.mul_comm w, hvw, Semiring.mul_one]
      have hy : ((u - 1) * z) * (u + 1) = u - 1 := by
        rw [Semiring.mul_assoc, CommSemiring.mul_comm z, huz, Semiring.mul_one]
      generalize s * u * w = x at hx
      generalize (u - 1) * z = y at hy
      have key : (-(x * x) + y * y - (1 + d * (x * x) * (y * y))) * (v * (u + 1) * (v * (u + 1)))
          = -((x * v) * (x * v)) * ((u + 1) * (u + 1)) + ((y * (u + 1)) * (y * (u + 1))) * (v * v)
            - (v * v) * ((u + 1) * (u + 1))
            - d * ((x * v) * (x * v)) * ((y * (u + 1)) * (y * (u + 1))) := by
        grind
      rw [key, hx, hy, hv]
      have hds : d * (s * s) = A - 2 := by rw [hs]; grind
      rw [show d * (s * u * (s * u)) = d * (s * s) * (u * u) by grind, hds,
        show s * u * (s * u) = s * s * (u * u) by grind, hs]
      clear key hx hy hne hvw huz hA2 hA4 hv hd hs hds
      grind
    · apply uOf_eq_of
      · show 1 - (u - 1) * (u + 1)⁻¹ ≠ 0
        intro h
        apply h2
        generalize (u + 1)⁻¹ = z at huz h
        grind
      · show u * (1 - (u - 1) * (u + 1)⁻¹) = 1 + (u - 1) * (u + 1)⁻¹
        generalize (u + 1)⁻¹ = z at huz
        grind

end Spec.EcGroup.Mont
