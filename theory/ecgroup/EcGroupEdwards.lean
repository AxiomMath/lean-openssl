module

@[expose] public section

/-!
# The twisted Edwards group law, from scratch

The affine addition law is complete over any field where `-1` is a square and `d` is not
(Bernstein, Birkner, Joye, Lange, Peters, *Twisted Edwards Curves*, 2008, Theorem 3.3).
-/

namespace Spec.EcGroup

open Lean.Grind

/-- A twisted Edwards curve `-x^2 + y^2 = 1 + d x^2 y^2` over a field `K`. -/
class EdwardsCurve (K : Type) [Field K] where
  d : K
  i : K
  i_mul_i : i * i = -1
  d_nonsquare : ∀ t : K, t * t ≠ d
  two_ne_zero : (2 : K) ≠ 0

namespace Edwards

variable {K : Type} [Field K] [EdwardsCurve K]

open EdwardsCurve (d)

/-- An affine point of the curve. -/
structure Point (K : Type) [Field K] [EdwardsCurve K] where
  x : K
  y : K
  on_curve : -(x * x) + y * y = 1 + d * (x * x) * (y * y)

theorem Point.ext' {P Q : Point K} (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  cases P; cases Q; cases hx; cases hy; rfl

/-! ## Field helpers -/

omit [EdwardsCurve K] in
theorem eq_of_sub_mul_eq_zero {u v c : K} (hc : c ≠ 0) (h : (u - v) * c = 0) : u = v := by
  rcases Field.of_mul_eq_zero h with h | h
  · grind
  · exact absurd h hc

omit [EdwardsCurve K] in
theorem mul_ne_zero' {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Field.of_mul_eq_zero h with h | h
  · exact ha h
  · exact hb h

omit [EdwardsCurve K] in
theorem div_mul_cancel' {a b : K} (hb : b ≠ 0) : a / b * b = a := Field.div_mul_cancel hb

omit [EdwardsCurve K] in
theorem sq_div_eq {N M c : K} (hM : M ≠ 0) (h : N * N = c * (M * M)) : (N / M) * (N / M) = c := by
  have hinv := Field.mul_inv_cancel hM
  rw [Field.div_eq_mul_inv]
  generalize M⁻¹ = w at hinv ⊢
  grind

omit [EdwardsCurve K] in
/-- `a / b = c / e` from `(a u)(e v) = (c v)(b u)`, with `u`, `v` that clear inner denominators. -/
theorem frac_eq {a b c e u v A B C E : K} (hb : b ≠ 0) (he : e ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha' : a * u = A) (hb' : b * u = B) (hc' : c * v = C) (he' : e * v = E)
    (key : A * E = C * B) : a / b = c / e := by
  have h1 : a * e = c * b := by
    apply eq_of_sub_mul_eq_zero (mul_ne_zero' hu hv)
    have : (a * e - c * b) * (u * v) = A * E - C * B := by
      rw [← ha', ← hb', ← hc', ← he']; grind
    rw [this, key]; grind
  have hb1 := Field.mul_inv_cancel hb
  have he1 := Field.mul_inv_cancel he
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  grind

/-! ## Completeness -/

/-- Completeness: `d x1 x2 y1 y2 ≠ ±1`, because `-1` is a square and `d` is not. -/
theorem denoms_ne_zero (P Q : Point K) :
    1 + d * P.x * Q.x * P.y * Q.y ≠ 0 ∧ 1 - d * P.x * Q.x * P.y * Q.y ≠ 0 := by
  have hpm : ∀ e : K, e = d * P.x * Q.x * P.y * Q.y → e * e ≠ 1 := by
    intro e he hee
    have c1 := P.on_curve
    have c2 := Q.on_curve
    have hi := EdwardsCurve.i_mul_i (K := K)
    have hns := EdwardsCurve.d_nonsquare (K := K)
    have h2 := EdwardsCurve.two_ne_zero (K := K)
    have hx1 : P.x * P.y ≠ 0 := by intro h; grind
    have hx2 : Q.x ≠ 0 := by intro h; grind
    have hi0 : EdwardsCurve.i (K := K) ≠ 0 := by intro h; grind
    have k1 : (EdwardsCurve.i * P.x + e * P.y) * (EdwardsCurve.i * P.x + e * P.y)
        = d * ((P.x * P.y) * (P.x * P.y)) * ((EdwardsCurve.i * Q.x + Q.y) * (EdwardsCurve.i * Q.x
            + Q.y)) := by
      grind
    have k2 : (EdwardsCurve.i * P.x - e * P.y) * (EdwardsCurve.i * P.x - e * P.y)
        = d * ((P.x * P.y) * (P.x * P.y)) * ((EdwardsCurve.i * Q.x - Q.y) * (EdwardsCurve.i * Q.x
            - Q.y)) := by
      grind
    by_cases hp : EdwardsCurve.i * Q.x + Q.y = 0
    · by_cases hm : EdwardsCurve.i * Q.x - Q.y = 0
      · have : (2 * EdwardsCurve.i) * Q.x = 0 := by grind
        rcases Field.of_mul_eq_zero this with h | h
        · exact mul_ne_zero' h2 hi0 h
        · exact hx2 h
      · have hden := mul_ne_zero' hx1 hm
        exact hns _ (sq_div_eq hden (by rw [k2]; grind))
    · have hden := mul_ne_zero' hx1 hp
      exact hns _ (sq_div_eq hden (by rw [k1]; grind))
  constructor
  · intro h
    exact hpm _ rfl (by grind)
  · intro h
    exact hpm _ rfl (by grind)

/-! ## The group law -/

/-- The neutral point `(0, 1)`. -/
def zero : Point K := ⟨0, 1, by grind⟩

/-- `-(x, y) = (-x, y)`. -/
def neg (P : Point K) : Point K := ⟨-P.x, P.y, by have := P.on_curve; grind⟩

omit [EdwardsCurve K] in
/-- The closure identity, with denominators cleared. -/
theorem closure_key (d x1 y1 x2 y2 : K)
    (e1 : -(x1 * x1) + y1 * y1 = 1 + d * (x1 * x1) * (y1 * y1))
    (e2 : -(x2 * x2) + y2 * y2 = 1 + d * (x2 * x2) * (y2 * y2)) :
    -((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2))
        * ((1 - d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2))
      + (y1 * y2 + x1 * x2) * (y1 * y2 + x1 * x2)
        * ((1 + d * x1 * x2 * y1 * y2) * (1 + d * x1 * x2 * y1 * y2))
      = (1 + d * x1 * x2 * y1 * y2) * (1 + d * x1 * x2 * y1 * y2)
        * ((1 - d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2))
      + d * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2))
        * ((y1 * y2 + x1 * x2) * (y1 * y2 + x1 * x2)) := by
  grind

/-- The `x` of `P + Q`. -/
def addX (P Q : Point K) : K := (P.x * Q.y + P.y * Q.x) / (1 + d * P.x * Q.x * P.y * Q.y)
/-- The `y` of `P + Q`. -/
def addY (P Q : Point K) : K := (P.y * Q.y + P.x * Q.x) / (1 - d * P.x * Q.x * P.y * Q.y)

/-- Closure: the sum is on the curve. -/
theorem add_on_curve (P Q : Point K) :
    -(addX P Q * addX P Q) + addY P Q * addY P Q
      = 1 + d * (addX P Q * addX P Q) * (addY P Q * addY P Q) := by
  obtain ⟨ha, hb⟩ := denoms_ne_zero P Q
  have hx3 : addX P Q * (1 + d * P.x * Q.x * P.y * Q.y) = P.x * Q.y + P.y * Q.x :=
    div_mul_cancel' ha
  have hy3 : addY P Q * (1 - d * P.x * Q.x * P.y * Q.y) = P.y * Q.y + P.x * Q.x :=
    div_mul_cancel' hb
  have c1 := P.on_curve
  have c2 := Q.on_curve
  have key := closure_key d P.x P.y Q.x Q.y c1 c2
  generalize addX P Q = X at hx3 ⊢
  generalize addY P Q = Y at hy3 ⊢
  generalize 1 + d * P.x * Q.x * P.y * Q.y = a at ha hx3 key
  generalize 1 - d * P.x * Q.x * P.y * Q.y = b at hb hy3 key
  rw [← hx3, ← hy3] at key
  apply eq_of_sub_mul_eq_zero (mul_ne_zero' (mul_ne_zero' ha ha) (mul_ne_zero' hb hb))
  grind

/-- The addition law of RFC 8032 §5.1.4, in affine form. -/
def add (P Q : Point K) : Point K := ⟨addX P Q, addY P Q, add_on_curve P Q⟩

theorem add_x (P Q : Point K) :
    (add P Q).x = (P.x * Q.y + P.y * Q.x) / (1 + d * P.x * Q.x * P.y * Q.y) := rfl
theorem add_y (P Q : Point K) :
    (add P Q).y = (P.y * Q.y + P.x * Q.x) / (1 - d * P.x * Q.x * P.y * Q.y) := rfl

theorem add_comm (P Q : Point K) : add P Q = add Q P := by
  apply Point.ext' <;> simp only [add_x, add_y]
  · rw [show P.x * Q.y + P.y * Q.x = Q.x * P.y + Q.y * P.x by grind,
      show d * P.x * Q.x * P.y * Q.y = d * Q.x * P.x * Q.y * P.y by grind]
  · rw [show P.y * Q.y + P.x * Q.x = Q.y * P.y + Q.x * P.x by grind,
      show d * P.x * Q.x * P.y * Q.y = d * Q.x * P.x * Q.y * P.y by grind]

theorem add_zero (P : Point K) : add P zero = P := by
  apply Point.ext' <;> simp only [add_x, add_y, zero]
  · rw [show P.x * 1 + P.y * 0 = P.x by grind, show (1 : K) + d * P.x * 0 * P.y * 1 = 1 by grind,
      Field.div_eq_mul_inv, Field.inv_one]; grind
  · rw [show P.y * 1 + P.x * 0 = P.y by grind, show (1 : K) - d * P.x * 0 * P.y * 1 = 1 by grind,
      Field.div_eq_mul_inv, Field.inv_one]; grind

theorem zero_add (P : Point K) : add zero P = P := by rw [add_comm, add_zero]

theorem add_neg (P : Point K) : add P (neg P) = zero := by
  obtain ⟨_, hb⟩ := denoms_ne_zero P (neg P)
  apply Point.ext' <;> simp only [add_x, add_y, zero, neg]
  · rw [show P.x * P.y + P.y * -P.x = 0 by grind, Field.div_eq_mul_inv]; grind
  · have c := P.on_curve
    simp only [neg] at hb
    rw [show P.y * P.y + P.x * -P.x = 1 - d * P.x * -P.x * P.y * P.y by grind]
    rw [Field.div_eq_mul_inv, Field.mul_inv_cancel hb]

theorem neg_add (P Q : Point K) : neg (add P Q) = add (neg P) (neg Q) := by
  apply Point.ext' <;> simp only [add_x, add_y, neg]
  · rw [show d * -P.x * -Q.x * P.y * Q.y = d * P.x * Q.x * P.y * Q.y by grind,
      show -P.x * Q.y + P.y * -Q.x = -(P.x * Q.y + P.y * Q.x) by grind,
      Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    grind
  · rw [show d * -P.x * -Q.x * P.y * Q.y = d * P.x * Q.x * P.y * Q.y by grind,
      show P.y * Q.y + -P.x * -Q.x = P.y * Q.y + P.x * Q.x by grind]

theorem neg_neg (P : Point K) : neg (neg P) = P := by
  apply Point.ext' <;> simp only [neg]; grind

theorem neg_zero : neg (zero : Point K) = zero := by
  apply Point.ext' <;> simp only [neg, zero]; grind

/-! ## Associativity

The cofactors below come from a reduction modulo `x_i^2 y_i^2 ↦ (y_i^2 - x_i^2 - 1)/d`, a
Gröbner basis of the three curve equations. -/

omit [EdwardsCurve K] in
theorem eq_of_sub_eq_comb {a b c1 c2 c3 e1 e2 e3 : K} (h : a - b = c1 * e1 + c2 * e2 + c3 * e3)
    (h1 : e1 = 0) (h2 : e2 = 0) (h3 : e3 = 0) : a = b := by
  rw [h1, h2, h3] at h; grind

omit [EdwardsCurve K] in
/-- The `x` half of associativity, with denominators cleared. -/
theorem assoc_x_key (d x1 y1 x2 y2 x3 y3 : K)
    (e1 : -(x1*x1) + y1*y1 - 1 - d*(x1*x1)*(y1*y1) = 0)
    (e2 : -(x2*x2) + y2*y2 - 1 - d*(x2*x2)*(y2*y2) = 0)
    (e3 : -(x3*x3) + y3*y3 - 1 - d*(x3*x3)*(y3*y3) = 0) :
    ((x1*y2 + y1*x2)*(1 - d*x1*x2*y1*y2)*y3 + (y1*y2 + x1*x2)*(1 + d*x1*x2*y1*y2)*x3)
        * ((1 + d*x2*x3*y2*y3)*(1 - d*x2*x3*y2*y3) + d*x1*y1*(x2*y3 + y2*x3)*(y2*y3 + x2*x3))
      = (x1*(y2*y3 + x2*x3)*(1 + d*x2*x3*y2*y3) + y1*(x2*y3 + y2*x3)*(1 - d*x2*x3*y2*y3))
        * ((1 + d*x1*x2*y1*y2)*(1 - d*x1*x2*y1*y2) + d*(x1*y2 + y1*x2)*(y1*y2 + x1*x2)*x3*y3) :=
  eq_of_sub_eq_comb
    (c1 :=
      (-d*d*x1*x2*x2*x2*x2*y2*y2*y2*x3*x3*y3 - d*d*x1*x2*x2*x2*y2*y2*y2*y2*x3*y3*y3
        + d*d*y1*x2*x2*x2*x2*y2*y2*y2*x3*y3*y3 + d*d*y1*x2*x2*x2*y2*y2*y2*y2*x3*x3*y3
        - d*x1*x2*x2*x2*x2*y2*x3*x3*y3 - d*x1*x2*x2*x2*y2*y2*x3*x3*x3 - d*x1*x2*x2*x2*y2*y2*x3
        + d*x1*x2*x2*y2*y2*y2*y3*y3*y3 - d*x1*x2*x2*y2*y2*y2*y3 + d*x1*x2*y2*y2*y2*y2*x3*y3*y3
        + d*y1*x2*x2*x2*x2*y2*x3*y3*y3 + d*y1*x2*x2*x2*y2*y2*y3*y3*y3 - d*y1*x2*x2*x2*y2*y2*y3
        - d*y1*x2*x2*y2*y2*y2*x3*x3*x3 - d*y1*x2*x2*y2*y2*y2*x3 - d*y1*x2*y2*y2*y2*y2*x3*x3*y3))
    (c2 :=
      (d*d*x1*x1*y1*x2*x2*y2*x3*x3*x3*y3*y3 - d*d*x1*x1*y1*x2*y2*y2*x3*x3*y3*y3*y3
        - d*d*x1*y1*y1*x2*x2*y2*x3*x3*y3*y3*y3 + d*d*x1*y1*y1*x2*y2*y2*x3*x3*x3*y3*y3
        + d*x1*x1*x1*x2*x2*y2*x3*x3*y3 + d*x1*x1*x1*x2*y2*y2*x3*y3*y3 + d*x1*x1*x1*x2*x3*x3*x3*y3*y3
        + d*x1*x1*x1*y2*x3*x3*y3*y3*y3 - d*x1*x1*y1*x2*x2*y2*x3*y3*y3 - d*x1*x1*y1*x2*y2*y2*x3*x3*y3
        + d*x1*x1*y1*x2*x3*x3*y3*y3*y3 + d*x1*x1*y1*y2*x3*x3*x3*y3*y3 - d*x1*y1*y1*x2*x2*y2*x3*x3*y3
        - d*x1*y1*y1*x2*y2*y2*x3*y3*y3 - d*x1*y1*y1*x2*x3*x3*x3*y3*y3 - d*x1*y1*y1*y2*x3*x3*y3*y3*y3
        + d*x1*x2*x2*y2*x3*x3*y3 + d*x1*x2*y2*y2*x3*y3*y3 + d*x1*x2*x3*x3*x3*y3*y3
        + d*x1*y2*x3*x3*y3*y3*y3 + d*y1*y1*y1*x2*x2*y2*x3*y3*y3 + d*y1*y1*y1*x2*y2*y2*x3*x3*y3
        - d*y1*y1*y1*x2*x3*x3*y3*y3*y3 - d*y1*y1*y1*y2*x3*x3*x3*y3*y3 - d*y1*x2*x2*y2*x3*y3*y3
        - d*y1*x2*y2*y2*x3*x3*y3 + d*y1*x2*x3*x3*y3*y3*y3 + d*y1*y2*x3*x3*x3*y3*y3
        + x1*x1*x1*x2*x3*x3*x3 - x1*x1*x1*x2*x3*y3*y3 + x1*x1*x1*x2*x3 + x1*x1*x1*y2*x3*x3*y3
        - x1*x1*x1*y2*y3*y3*y3 + x1*x1*x1*y2*y3 + x1*x1*y1*x2*x3*x3*y3 - x1*x1*y1*x2*y3*y3*y3
        + x1*x1*y1*x2*y3 + x1*x1*y1*y2*x3*x3*x3 - x1*x1*y1*y2*x3*y3*y3 + x1*x1*y1*y2*x3
        - x1*y1*y1*x2*x3*x3*x3 + x1*y1*y1*x2*x3*y3*y3 - x1*y1*y1*x2*x3 - x1*y1*y1*y2*x3*x3*y3
        + x1*y1*y1*y2*y3*y3*y3 - x1*y1*y1*y2*y3 + x1*x2*x3*x3*x3 - x1*x2*x3*y3*y3 + x1*x2*x3
        + x1*y2*x3*x3*y3 - x1*y2*y3*y3*y3 + x1*y2*y3 - y1*y1*y1*x2*x3*x3*y3 + y1*y1*y1*x2*y3*y3*y3
        - y1*y1*y1*x2*y3 - y1*y1*y1*y2*x3*x3*x3 + y1*y1*y1*y2*x3*y3*y3 - y1*y1*y1*y2*x3
        + y1*x2*x3*x3*y3 - y1*x2*y3*y3*y3 + y1*x2*y3 + y1*y2*x3*x3*x3 - y1*y2*x3*y3*y3 + y1*y2*x3))
    (c3 :=
      (-d*x1*x1*y1*x2*x2*y2*x3 + d*x1*x1*y1*x2*y2*y2*y3 + d*x1*y1*y1*x2*x2*y2*y3
        - d*x1*y1*y1*x2*y2*y2*x3 - x1*x1*x1*x2*x2*x2*x3 - x1*x1*x1*x2*x2*y2*y3
        + x1*x1*x1*x2*y2*y2*x3 - x1*x1*x1*x2*x3 + x1*x1*x1*y2*y2*y2*y3 - x1*x1*x1*y2*y3
        - x1*x1*y1*x2*x2*x2*y3 - x1*x1*y1*x2*x2*y2*x3 + x1*x1*y1*x2*y2*y2*y3 - x1*x1*y1*x2*y3
        + x1*x1*y1*y2*y2*y2*x3 - x1*x1*y1*y2*x3 + x1*y1*y1*x2*x2*x2*x3 + x1*y1*y1*x2*x2*y2*y3
        - x1*y1*y1*x2*y2*y2*x3 + x1*y1*y1*x2*x3 - x1*y1*y1*y2*y2*y2*y3 + x1*y1*y1*y2*y3
        - x1*x2*x2*x2*x3 - x1*x2*x2*y2*y3 + x1*x2*y2*y2*x3 - x1*x2*x3 + x1*y2*y2*y2*y3 - x1*y2*y3
        + y1*y1*y1*x2*x2*x2*y3 + y1*y1*y1*x2*x2*y2*x3 - y1*y1*y1*x2*y2*y2*y3 + y1*y1*y1*x2*y3
        - y1*y1*y1*y2*y2*y2*x3 + y1*y1*y1*y2*x3 - y1*x2*x2*x2*y3 - y1*x2*x2*y2*x3 + y1*x2*y2*y2*y3
        - y1*x2*y3 + y1*y2*y2*y2*x3 - y1*y2*x3))
    (by grind) e1 e2 e3

omit [EdwardsCurve K] in
/-- The `y` half of associativity, with denominators cleared. -/
theorem assoc_y_key (d x1 y1 x2 y2 x3 y3 : K)
    (e1 : -(x1*x1) + y1*y1 - 1 - d*(x1*x1)*(y1*y1) = 0)
    (e2 : -(x2*x2) + y2*y2 - 1 - d*(x2*x2)*(y2*y2) = 0)
    (e3 : -(x3*x3) + y3*y3 - 1 - d*(x3*x3)*(y3*y3) = 0) :
    ((y1*y2 + x1*x2)*(1 + d*x1*x2*y1*y2)*y3 + (x1*y2 + y1*x2)*(1 - d*x1*x2*y1*y2)*x3)
        * ((1 + d*x2*x3*y2*y3)*(1 - d*x2*x3*y2*y3) - d*x1*y1*(x2*y3 + y2*x3)*(y2*y3 + x2*x3))
      = (y1*(y2*y3 + x2*x3)*(1 + d*x2*x3*y2*y3) + x1*(x2*y3 + y2*x3)*(1 - d*x2*x3*y2*y3))
        * ((1 + d*x1*x2*y1*y2)*(1 - d*x1*x2*y1*y2) - d*(x1*y2 + y1*x2)*(y1*y2 + x1*x2)*x3*y3) :=
  eq_of_sub_eq_comb
    (c1 :=
      (d*d*x1*x2*x2*x2*x2*y2*y2*y2*x3*y3*y3 + d*d*x1*x2*x2*x2*y2*y2*y2*y2*x3*x3*y3
        - d*d*y1*x2*x2*x2*x2*y2*y2*y2*x3*x3*y3 - d*d*y1*x2*x2*x2*y2*y2*y2*y2*x3*y3*y3
        + d*x1*x2*x2*x2*x2*y2*x3*y3*y3 + d*x1*x2*x2*x2*y2*y2*y3*y3*y3 - d*x1*x2*x2*x2*y2*y2*y3
        - d*x1*x2*x2*y2*y2*y2*x3*x3*x3 - d*x1*x2*x2*y2*y2*y2*x3 - d*x1*x2*y2*y2*y2*y2*x3*x3*y3
        - d*y1*x2*x2*x2*x2*y2*x3*x3*y3 - d*y1*x2*x2*x2*y2*y2*x3*x3*x3 - d*y1*x2*x2*x2*y2*y2*x3
        + d*y1*x2*x2*y2*y2*y2*y3*y3*y3 - d*y1*x2*x2*y2*y2*y2*y3 + d*y1*x2*y2*y2*y2*y2*x3*y3*y3))
    (c2 :=
      (d*d*x1*x1*y1*x2*x2*y2*x3*x3*y3*y3*y3 - d*d*x1*x1*y1*x2*y2*y2*x3*x3*x3*y3*y3
        - d*d*x1*y1*y1*x2*x2*y2*x3*x3*x3*y3*y3 + d*d*x1*y1*y1*x2*y2*y2*x3*x3*y3*y3*y3
        - d*x1*x1*x1*x2*x2*y2*x3*y3*y3 - d*x1*x1*x1*x2*y2*y2*x3*x3*y3 + d*x1*x1*x1*x2*x3*x3*y3*y3*y3
        + d*x1*x1*x1*y2*x3*x3*x3*y3*y3 + d*x1*x1*y1*x2*x2*y2*x3*x3*y3 + d*x1*x1*y1*x2*y2*y2*x3*y3*y3
        + d*x1*x1*y1*x2*x3*x3*x3*y3*y3 + d*x1*x1*y1*y2*x3*x3*y3*y3*y3 + d*x1*y1*y1*x2*x2*y2*x3*y3*y3
        + d*x1*y1*y1*x2*y2*y2*x3*x3*y3 - d*x1*y1*y1*x2*x3*x3*y3*y3*y3 - d*x1*y1*y1*y2*x3*x3*x3*y3*y3
        - d*x1*x2*x2*y2*x3*y3*y3 - d*x1*x2*y2*y2*x3*x3*y3 + d*x1*x2*x3*x3*y3*y3*y3
        + d*x1*y2*x3*x3*x3*y3*y3 - d*y1*y1*y1*x2*x2*y2*x3*x3*y3 - d*y1*y1*y1*x2*y2*y2*x3*y3*y3
        - d*y1*y1*y1*x2*x3*x3*x3*y3*y3 - d*y1*y1*y1*y2*x3*x3*y3*y3*y3 + d*y1*x2*x2*y2*x3*x3*y3
        + d*y1*x2*y2*y2*x3*y3*y3 + d*y1*x2*x3*x3*x3*y3*y3 + d*y1*y2*x3*x3*y3*y3*y3
        + x1*x1*x1*x2*x3*x3*y3 - x1*x1*x1*x2*y3*y3*y3 + x1*x1*x1*x2*y3 + x1*x1*x1*y2*x3*x3*x3
        - x1*x1*x1*y2*x3*y3*y3 + x1*x1*x1*y2*x3 + x1*x1*y1*x2*x3*x3*x3 - x1*x1*y1*x2*x3*y3*y3
        + x1*x1*y1*x2*x3 + x1*x1*y1*y2*x3*x3*y3 - x1*x1*y1*y2*y3*y3*y3 + x1*x1*y1*y2*y3
        - x1*y1*y1*x2*x3*x3*y3 + x1*y1*y1*x2*y3*y3*y3 - x1*y1*y1*x2*y3 - x1*y1*y1*y2*x3*x3*x3
        + x1*y1*y1*y2*x3*y3*y3 - x1*y1*y1*y2*x3 + x1*x2*x3*x3*y3 - x1*x2*y3*y3*y3 + x1*x2*y3
        + x1*y2*x3*x3*x3 - x1*y2*x3*y3*y3 + x1*y2*x3 - y1*y1*y1*x2*x3*x3*x3 + y1*y1*y1*x2*x3*y3*y3
        - y1*y1*y1*x2*x3 - y1*y1*y1*y2*x3*x3*y3 + y1*y1*y1*y2*y3*y3*y3 - y1*y1*y1*y2*y3
        + y1*x2*x3*x3*x3 - y1*x2*x3*y3*y3 + y1*x2*x3 + y1*y2*x3*x3*y3 - y1*y2*y3*y3*y3 + y1*y2*y3))
    (c3 :=
      (-d*x1*x1*y1*x2*x2*y2*y3 + d*x1*x1*y1*x2*y2*y2*x3 + d*x1*y1*y1*x2*x2*y2*x3
        - d*x1*y1*y1*x2*y2*y2*y3 - x1*x1*x1*x2*x2*x2*y3 - x1*x1*x1*x2*x2*y2*x3
        + x1*x1*x1*x2*y2*y2*y3 - x1*x1*x1*x2*y3 + x1*x1*x1*y2*y2*y2*x3 - x1*x1*x1*y2*x3
        - x1*x1*y1*x2*x2*x2*x3 - x1*x1*y1*x2*x2*y2*y3 + x1*x1*y1*x2*y2*y2*x3 - x1*x1*y1*x2*x3
        + x1*x1*y1*y2*y2*y2*y3 - x1*x1*y1*y2*y3 + x1*y1*y1*x2*x2*x2*y3 + x1*y1*y1*x2*x2*y2*x3
        - x1*y1*y1*x2*y2*y2*y3 + x1*y1*y1*x2*y3 - x1*y1*y1*y2*y2*y2*x3 + x1*y1*y1*y2*x3
        - x1*x2*x2*x2*y3 - x1*x2*x2*y2*x3 + x1*x2*y2*y2*y3 - x1*x2*y3 + x1*y2*y2*y2*x3 - x1*y2*x3
        + y1*y1*y1*x2*x2*x2*x3 + y1*y1*y1*x2*x2*y2*y3 - y1*y1*y1*x2*y2*y2*x3 + y1*y1*y1*x2*x3
        - y1*y1*y1*y2*y2*y2*y3 + y1*y1*y1*y2*y3 - y1*x2*x2*x2*x3 - y1*x2*x2*y2*y3 + y1*x2*y2*y2*x3
        - y1*x2*x3 + y1*y2*y2*y2*y3 - y1*y2*y3))
    (by grind) e1 e2 e3

theorem add_assoc (P1 P2 P3 : Point K) : add (add P1 P2) P3 = add P1 (add P2 P3) := by
  obtain ⟨p12, m12⟩ := denoms_ne_zero P1 P2
  obtain ⟨p23, m23⟩ := denoms_ne_zero P2 P3
  obtain ⟨pl, ml⟩ := denoms_ne_zero (add P1 P2) P3
  obtain ⟨pr, mr⟩ := denoms_ne_zero P1 (add P2 P3)
  have e1 : -(P1.x * P1.x) + P1.y * P1.y - 1 - d * (P1.x * P1.x) * (P1.y * P1.y) = 0 := by
    have := P1.on_curve; grind
  have e2 : -(P2.x * P2.x) + P2.y * P2.y - 1 - d * (P2.x * P2.x) * (P2.y * P2.y) = 0 := by
    have := P2.on_curve; grind
  have e3 : -(P3.x * P3.x) + P3.y * P3.y - 1 - d * (P3.x * P3.x) * (P3.y * P3.y) = 0 := by
    have := P3.on_curve; grind
  have hx12 := div_mul_cancel' (a := P1.x * P2.y + P1.y * P2.x) p12
  have hy12 := div_mul_cancel' (a := P1.y * P2.y + P1.x * P2.x) m12
  have hx23 := div_mul_cancel' (a := P2.x * P3.y + P2.y * P3.x) p23
  have hy23 := div_mul_cancel' (a := P2.y * P3.y + P2.x * P3.x) m23
  have hu := mul_ne_zero' p12 m12
  have hv := mul_ne_zero' p23 m23
  apply Point.ext' <;> simp only [add_x, add_y] at pl ml pr mr ⊢ <;>
  generalize (P1.x * P2.y + P1.y * P2.x) / (1 + d * P1.x * P2.x * P1.y * P2.y) = x12
    at hx12 pl ml pr mr ⊢ <;>
  generalize (P1.y * P2.y + P1.x * P2.x) / (1 - d * P1.x * P2.x * P1.y * P2.y) = y12
    at hy12 pl ml pr mr ⊢ <;>
  generalize (P2.x * P3.y + P2.y * P3.x) / (1 + d * P2.x * P3.x * P2.y * P3.y) = x23
    at hx23 pl ml pr mr ⊢ <;>
  generalize (P2.y * P3.y + P2.x * P3.x) / (1 - d * P2.x * P3.x * P2.y * P3.y) = y23
    at hy23 pl ml pr mr ⊢
  · exact frac_eq pl pr hu hv (by rw [← hx12, ← hy12]; grind) (by rw [← hx12, ← hy12]; grind)
      (by rw [← hx23, ← hy23]; grind) (by rw [← hx23, ← hy23]; grind)
      (assoc_x_key d P1.x P1.y P2.x P2.y P3.x P3.y e1 e2 e3)
  · exact frac_eq ml mr hu hv (by rw [← hx12, ← hy12]; grind) (by rw [← hx12, ← hy12]; grind)
      (by rw [← hx23, ← hy23]; grind) (by rw [← hx23, ← hy23]; grind)
      (assoc_y_key d P1.x P1.y P2.x P2.y P3.x P3.y e1 e2 e3)

/-! ## Scalar multiplication -/

/-- `[n]P`: `[0]P = O`, `[n+1]P = [n]P + P`. -/
def smul : Nat → Point K → Point K
  | 0, _ => zero
  | n + 1, P => add (smul n P) P

theorem smul_zero_left (P : Point K) : smul 0 P = zero := rfl
theorem smul_succ (n : Nat) (P : Point K) : smul (n + 1) P = add (smul n P) P := rfl

theorem smul_one (P : Point K) : smul 1 P = P := by
  rw [smul_succ, smul_zero_left, zero_add]

theorem smul_add (m n : Nat) (P : Point K) : smul (m + n) P = add (smul m P) (smul n P) := by
  induction n with
  | zero => rw [Nat.add_zero, smul_zero_left, add_zero]
  | succ n ih => rw [← Nat.add_assoc, smul_succ, ih, smul_succ, add_assoc]

theorem smul_mul (m n : Nat) (P : Point K) : smul (m * n) P = smul m (smul n P) := by
  induction m with
  | zero => rw [Nat.zero_mul, smul_zero_left, smul_zero_left]
  | succ m ih => rw [Nat.succ_mul, smul_add, ih, smul_succ]

theorem smul_zero (n : Nat) : smul n (zero : Point K) = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [smul_succ, ih, add_zero]

theorem smul_neg (n : Nat) (P : Point K) : smul n (neg P) = neg (smul n P) := by
  induction n with
  | zero => rw [smul_zero_left, smul_zero_left, neg_zero]
  | succ n ih => rw [smul_succ, smul_succ, ih, neg_add]

theorem smul_mod_of_smul_eq_zero {l : Nat} {P : Point K} (h : smul l P = zero) (n : Nat) :
    smul n P = smul (n % l) P := by
  conv => lhs; rw [← Nat.div_add_mod n l]
  rw [smul_add, Nat.mul_comm, smul_mul, h, smul_zero, zero_add]

theorem smul_congr_mod {l : Nat} {P : Point K} (h : smul l P = zero) {m n : Nat}
    (hmn : m % l = n % l) : smul m P = smul n P := by
  rw [smul_mod_of_smul_eq_zero h m, smul_mod_of_smul_eq_zero h n, hmn]

end Edwards

end Spec.EcGroup
