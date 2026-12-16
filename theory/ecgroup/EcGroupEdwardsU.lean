module

public import EcGroupEdwards

@[expose] public section

/-!
# The Edwards group law with `a = 1`, from scratch

The curve `x^2 + y^2 = 1 + d x^2 y^2` (Edwards' original form, RFC 8032 §5.2's edwards448). Its
addition law is complete over any field where `d` is not a square (Bernstein, Lange, *Faster
addition and doubling on elliptic curves*, 2007, Theorem 3.3; `-1` need not be a square, unlike
`EcGroupEdwards`'s `-x^2 + y^2`). The proofs follow `EcGroupEdwards`, with its field helpers.
-/

namespace Spec.EcGroup

open Lean.Grind

/-- An Edwards curve `x^2 + y^2 = 1 + d x^2 y^2` over a field `K`. -/
class UEdwardsCurve (K : Type) [Field K] where
  d : K
  d_nonsquare : ∀ t : K, t * t ≠ d
  two_ne_zero : (2 : K) ≠ 0

namespace UEdwards

open Edwards (eq_of_sub_mul_eq_zero mul_ne_zero' div_mul_cancel' sq_div_eq frac_eq eq_of_sub_eq_comb)

variable {K : Type} [Field K] [UEdwardsCurve K]

open UEdwardsCurve (d)

/-- An affine point of the curve. -/
structure Point (K : Type) [Field K] [UEdwardsCurve K] where
  x : K
  y : K
  on_curve : x * x + y * y = 1 + d * (x * x) * (y * y)

theorem Point.ext' {P Q : Point K} (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  cases P; cases Q; cases hx; cases hy; rfl

instance [DecidableEq K] : DecidableEq (Point K) := fun P Q =>
  if h : P.x = Q.x ∧ P.y = Q.y then isTrue (Point.ext' h.1 h.2)
  else isFalse (fun e => h ⟨congrArg Point.x e, congrArg Point.y e⟩)

/-! ## Completeness -/

/-- Completeness: `d x1 x2 y1 y2 ≠ ±1`, because `d` is not a square. -/
theorem denoms_ne_zero (P Q : Point K) :
    1 + d * P.x * Q.x * P.y * Q.y ≠ 0 ∧ 1 - d * P.x * Q.x * P.y * Q.y ≠ 0 := by
  have hpm : ∀ e : K, e = d * P.x * Q.x * P.y * Q.y → e * e ≠ 1 := by
    intro e he hee
    have c1 := P.on_curve
    have c2 := Q.on_curve
    have hns := UEdwardsCurve.d_nonsquare (K := K)
    have h2 := UEdwardsCurve.two_ne_zero (K := K)
    have hx1 : P.x * P.y ≠ 0 := by intro h; grind
    have k1 : (e * P.y - P.x) * (e * P.y - P.x)
        = d * ((P.x * P.y) * (P.x * P.y)) * ((Q.y - Q.x) * (Q.y - Q.x)) := by
      grind
    have k2 : (P.x + e * P.y) * (P.x + e * P.y)
        = d * ((P.x * P.y) * (P.x * P.y)) * ((Q.y + Q.x) * (Q.y + Q.x)) := by
      grind
    by_cases hp : Q.y - Q.x = 0
    · by_cases hm : Q.y + Q.x = 0
      · have hy : 2 * Q.y = 0 := by grind
        rcases Field.of_mul_eq_zero hy with h | h
        · exact h2 h
        · have hx : Q.x = 0 := by grind
          rw [h, hx] at c2; grind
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

omit [UEdwardsCurve K] in
/-- The closure identity, with denominators cleared. -/
theorem closure_key (d x1 y1 x2 y2 : K)
    (e1 : x1 * x1 + y1 * y1 = 1 + d * (x1 * x1) * (y1 * y1))
    (e2 : x2 * x2 + y2 * y2 = 1 + d * (x2 * x2) * (y2 * y2)) :
    (x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)
        * ((1 - d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2))
      + (y1 * y2 - x1 * x2) * (y1 * y2 - x1 * x2)
        * ((1 + d * x1 * x2 * y1 * y2) * (1 + d * x1 * x2 * y1 * y2))
      = (1 + d * x1 * x2 * y1 * y2) * (1 + d * x1 * x2 * y1 * y2)
        * ((1 - d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2))
      + d * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2))
        * ((y1 * y2 - x1 * x2) * (y1 * y2 - x1 * x2)) := by
  grind

/-- The `x` of `P + Q`. -/
def addX (P Q : Point K) : K := (P.x * Q.y + P.y * Q.x) / (1 + d * P.x * Q.x * P.y * Q.y)
/-- The `y` of `P + Q`. -/
def addY (P Q : Point K) : K := (P.y * Q.y - P.x * Q.x) / (1 - d * P.x * Q.x * P.y * Q.y)

/-- Closure: the sum is on the curve. -/
theorem add_on_curve (P Q : Point K) :
    addX P Q * addX P Q + addY P Q * addY P Q
      = 1 + d * (addX P Q * addX P Q) * (addY P Q * addY P Q) := by
  obtain ⟨ha, hb⟩ := denoms_ne_zero P Q
  have hx3 : addX P Q * (1 + d * P.x * Q.x * P.y * Q.y) = P.x * Q.y + P.y * Q.x :=
    div_mul_cancel' ha
  have hy3 : addY P Q * (1 - d * P.x * Q.x * P.y * Q.y) = P.y * Q.y - P.x * Q.x :=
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

/-- The addition law of RFC 8032 §5.2.4, in affine form. -/
def add (P Q : Point K) : Point K := ⟨addX P Q, addY P Q, add_on_curve P Q⟩

theorem add_x (P Q : Point K) :
    (add P Q).x = (P.x * Q.y + P.y * Q.x) / (1 + d * P.x * Q.x * P.y * Q.y) := rfl
theorem add_y (P Q : Point K) :
    (add P Q).y = (P.y * Q.y - P.x * Q.x) / (1 - d * P.x * Q.x * P.y * Q.y) := rfl

theorem add_comm (P Q : Point K) : add P Q = add Q P := by
  apply Point.ext' <;> simp only [add_x, add_y]
  · rw [show P.x * Q.y + P.y * Q.x = Q.x * P.y + Q.y * P.x by grind,
      show d * P.x * Q.x * P.y * Q.y = d * Q.x * P.x * Q.y * P.y by grind]
  · rw [show P.y * Q.y - P.x * Q.x = Q.y * P.y - Q.x * P.x by grind,
      show d * P.x * Q.x * P.y * Q.y = d * Q.x * P.x * Q.y * P.y by grind]

theorem add_zero (P : Point K) : add P zero = P := by
  apply Point.ext' <;> simp only [add_x, add_y, zero]
  · rw [show P.x * 1 + P.y * 0 = P.x by grind, show (1 : K) + d * P.x * 0 * P.y * 1 = 1 by grind,
      Field.div_eq_mul_inv, Field.inv_one]; grind
  · rw [show P.y * 1 - P.x * 0 = P.y by grind, show (1 : K) - d * P.x * 0 * P.y * 1 = 1 by grind,
      Field.div_eq_mul_inv, Field.inv_one]; grind

theorem zero_add (P : Point K) : add zero P = P := by rw [add_comm, add_zero]

theorem add_neg (P : Point K) : add P (neg P) = zero := by
  obtain ⟨_, hb⟩ := denoms_ne_zero P (neg P)
  apply Point.ext' <;> simp only [add_x, add_y, zero, neg]
  · rw [show P.x * P.y + P.y * -P.x = 0 by grind, Field.div_eq_mul_inv]; grind
  · have c := P.on_curve
    simp only [neg] at hb
    rw [show P.y * P.y - P.x * -P.x = 1 - d * P.x * -P.x * P.y * P.y by grind]
    rw [Field.div_eq_mul_inv, Field.mul_inv_cancel hb]

theorem neg_add (P Q : Point K) : neg (add P Q) = add (neg P) (neg Q) := by
  apply Point.ext' <;> simp only [add_x, add_y, neg]
  · rw [show d * -P.x * -Q.x * P.y * Q.y = d * P.x * Q.x * P.y * Q.y by grind,
      show -P.x * Q.y + P.y * -Q.x = -(P.x * Q.y + P.y * Q.x) by grind,
      Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    grind
  · rw [show d * -P.x * -Q.x * P.y * Q.y = d * P.x * Q.x * P.y * Q.y by grind,
      show P.y * Q.y - -P.x * -Q.x = P.y * Q.y - P.x * Q.x by grind]

theorem neg_neg (P : Point K) : neg (neg P) = P := by
  apply Point.ext' <;> simp only [neg]; grind

theorem neg_zero : neg (zero : Point K) = zero := by
  apply Point.ext' <;> simp only [neg, zero]; grind

/-! ## Associativity

The cofactors below come from a reduction modulo the three curve equations, whose leading terms
`d x_i^2 y_i^2` (graded reverse lexicographic order) are coprime. -/

omit [UEdwardsCurve K] in
/-- The `x` half of associativity, with denominators cleared. -/
theorem assoc_x_key (d x1 y1 x2 y2 x3 y3 : K)
    (e1 : x1*x1 + y1*y1 - 1 - d*(x1*x1)*(y1*y1) = 0)
    (e2 : x2*x2 + y2*y2 - 1 - d*(x2*x2)*(y2*y2) = 0)
    (e3 : x3*x3 + y3*y3 - 1 - d*(x3*x3)*(y3*y3) = 0) :
    ((x1*y2 + y1*x2)*(1 - d*x1*x2*y1*y2)*y3 + (y1*y2 - x1*x2)*(1 + d*x1*x2*y1*y2)*x3)
        * ((1 + d*x2*x3*y2*y3)*(1 - d*x2*x3*y2*y3) + d*x1*y1*(x2*y3 + y2*x3)*(y2*y3 - x2*x3))
      = (x1*(y2*y3 - x2*x3)*(1 + d*x2*x3*y2*y3) + y1*(x2*y3 + y2*x3)*(1 - d*x2*x3*y2*y3))
        * ((1 + d*x1*x2*y1*y2)*(1 - d*x1*x2*y1*y2) + d*(x1*y2 + y1*x2)*(y1*y2 - x1*x2)*x3*y3) :=
  eq_of_sub_eq_comb
    (c1 :=
      (d*d*x1*x2*x2*x2*x2*y2*y2*y2*x3*x3*y3 - d*d*x1*x2*x2*x2*y2*y2*y2*y2*x3*y3*y3
        + d*d*y1*x2*x2*x2*x2*y2*y2*y2*x3*y3*y3 + d*d*y1*x2*x2*x2*y2*y2*y2*y2*x3*x3*y3
        - d*x1*x2*x2*x2*x2*y2*x3*x3*y3 - d*x1*x2*x2*x2*y2*y2*x3*x3*x3 + d*x1*x2*x2*x2*y2*y2*x3
        + d*x1*x2*x2*y2*y2*y2*y3*y3*y3 - d*x1*x2*x2*y2*y2*y2*y3 + d*x1*x2*y2*y2*y2*y2*x3*y3*y3
        - d*y1*x2*x2*x2*x2*y2*x3*y3*y3 + d*y1*x2*x2*x2*y2*y2*y3*y3*y3 - d*y1*x2*x2*x2*y2*y2*y3
        + d*y1*x2*x2*y2*y2*y2*x3*x3*x3 - d*y1*x2*x2*y2*y2*y2*x3 - d*y1*x2*y2*y2*y2*y2*x3*x3*y3))
    (c2 :=
      (-d*d*x1*x1*y1*x2*x2*y2*x3*x3*x3*y3*y3 - d*d*x1*x1*y1*x2*y2*y2*x3*x3*y3*y3*y3
        - d*d*x1*y1*y1*x2*x2*y2*x3*x3*y3*y3*y3 + d*d*x1*y1*y1*x2*y2*y2*x3*x3*x3*y3*y3
        + d*x1*x1*x1*x2*x2*y2*x3*x3*y3 - d*x1*x1*x1*x2*y2*y2*x3*y3*y3
        + d*x1*x1*x1*x2*x3*x3*x3*y3*y3 - d*x1*x1*x1*y2*x3*x3*y3*y3*y3
        + d*x1*x1*y1*x2*x2*y2*x3*y3*y3 + d*x1*x1*y1*x2*y2*y2*x3*x3*y3
        - d*x1*x1*y1*x2*x3*x3*y3*y3*y3 - d*x1*x1*y1*y2*x3*x3*x3*y3*y3
        + d*x1*y1*y1*x2*x2*y2*x3*x3*y3 - d*x1*y1*y1*x2*y2*y2*x3*y3*y3
        + d*x1*y1*y1*x2*x3*x3*x3*y3*y3 - d*x1*y1*y1*y2*x3*x3*y3*y3*y3 - d*x1*x2*x2*y2*x3*x3*y3
        + d*x1*x2*y2*y2*x3*y3*y3 - d*x1*x2*x3*x3*x3*y3*y3 + d*x1*y2*x3*x3*y3*y3*y3
        + d*y1*y1*y1*x2*x2*y2*x3*y3*y3 + d*y1*y1*y1*x2*y2*y2*x3*x3*y3
        - d*y1*y1*y1*x2*x3*x3*y3*y3*y3 - d*y1*y1*y1*y2*x3*x3*x3*y3*y3 - d*y1*x2*x2*y2*x3*y3*y3
        - d*y1*x2*y2*y2*x3*x3*y3 + d*y1*x2*x3*x3*y3*y3*y3 + d*y1*y2*x3*x3*x3*y3*y3
        - x1*x1*x1*x2*x3*x3*x3 - x1*x1*x1*x2*x3*y3*y3 + x1*x1*x1*x2*x3 + x1*x1*x1*y2*x3*x3*y3
        + x1*x1*x1*y2*y3*y3*y3 - x1*x1*x1*y2*y3 + x1*x1*y1*x2*x3*x3*y3 + x1*x1*y1*x2*y3*y3*y3
        - x1*x1*y1*x2*y3 + x1*x1*y1*y2*x3*x3*x3 + x1*x1*y1*y2*x3*y3*y3 - x1*x1*y1*y2*x3
        - x1*y1*y1*x2*x3*x3*x3 - x1*y1*y1*x2*x3*y3*y3 + x1*y1*y1*x2*x3 + x1*y1*y1*y2*x3*x3*y3
        + x1*y1*y1*y2*y3*y3*y3 - x1*y1*y1*y2*y3 + x1*x2*x3*x3*x3 + x1*x2*x3*y3*y3 - x1*x2*x3
        - x1*y2*x3*x3*y3 - x1*y2*y3*y3*y3 + x1*y2*y3 + y1*y1*y1*x2*x3*x3*y3 + y1*y1*y1*x2*y3*y3*y3
        - y1*y1*y1*x2*y3 + y1*y1*y1*y2*x3*x3*x3 + y1*y1*y1*y2*x3*y3*y3 - y1*y1*y1*y2*x3
        - y1*x2*x3*x3*y3 - y1*x2*y3*y3*y3 + y1*x2*y3 - y1*y2*x3*x3*x3 - y1*y2*x3*y3*y3 + y1*y2*x3))
    (c3 :=
      (d*x1*x1*y1*x2*x2*y2*x3 + d*x1*x1*y1*x2*y2*y2*y3 + d*x1*y1*y1*x2*x2*y2*y3
        - d*x1*y1*y1*x2*y2*y2*x3 + x1*x1*x1*x2*x2*x2*x3 - x1*x1*x1*x2*x2*y2*y3
        + x1*x1*x1*x2*y2*y2*x3 - x1*x1*x1*x2*x3 - x1*x1*x1*y2*y2*y2*y3 + x1*x1*x1*y2*y3
        - x1*x1*y1*x2*x2*x2*y3 - x1*x1*y1*x2*x2*y2*x3 - x1*x1*y1*x2*y2*y2*y3 + x1*x1*y1*x2*y3
        - x1*x1*y1*y2*y2*y2*x3 + x1*x1*y1*y2*x3 + x1*y1*y1*x2*x2*x2*x3 - x1*y1*y1*x2*x2*y2*y3
        + x1*y1*y1*x2*y2*y2*x3 - x1*y1*y1*x2*x3 - x1*y1*y1*y2*y2*y2*y3 + x1*y1*y1*y2*y3
        - x1*x2*x2*x2*x3 + x1*x2*x2*y2*y3 - x1*x2*y2*y2*x3 + x1*x2*x3 + x1*y2*y2*y2*y3 - x1*y2*y3
        - y1*y1*y1*x2*x2*x2*y3 - y1*y1*y1*x2*x2*y2*x3 - y1*y1*y1*x2*y2*y2*y3 + y1*y1*y1*x2*y3
        - y1*y1*y1*y2*y2*y2*x3 + y1*y1*y1*y2*x3 + y1*x2*x2*x2*y3 + y1*x2*x2*y2*x3 + y1*x2*y2*y2*y3
        - y1*x2*y3 + y1*y2*y2*y2*x3 - y1*y2*x3))
    (by grind) e1 e2 e3

omit [UEdwardsCurve K] in
/-- The `y` half of associativity, with denominators cleared. -/
theorem assoc_y_key (d x1 y1 x2 y2 x3 y3 : K)
    (e1 : x1*x1 + y1*y1 - 1 - d*(x1*x1)*(y1*y1) = 0)
    (e2 : x2*x2 + y2*y2 - 1 - d*(x2*x2)*(y2*y2) = 0)
    (e3 : x3*x3 + y3*y3 - 1 - d*(x3*x3)*(y3*y3) = 0) :
    ((y1*y2 - x1*x2)*(1 + d*x1*x2*y1*y2)*y3 - (x1*y2 + y1*x2)*(1 - d*x1*x2*y1*y2)*x3)
        * ((1 + d*x2*x3*y2*y3)*(1 - d*x2*x3*y2*y3) - d*x1*y1*(x2*y3 + y2*x3)*(y2*y3 - x2*x3))
      = (y1*(y2*y3 - x2*x3)*(1 + d*x2*x3*y2*y3) - x1*(x2*y3 + y2*x3)*(1 - d*x2*x3*y2*y3))
        * ((1 + d*x1*x2*y1*y2)*(1 - d*x1*x2*y1*y2) - d*(x1*y2 + y1*x2)*(y1*y2 - x1*x2)*x3*y3) :=
  eq_of_sub_eq_comb
    (c1 :=
      (-d*d*x1*x2*x2*x2*x2*y2*y2*y2*x3*y3*y3 - d*d*x1*x2*x2*x2*y2*y2*y2*y2*x3*x3*y3
        + d*d*y1*x2*x2*x2*x2*y2*y2*y2*x3*x3*y3 - d*d*y1*x2*x2*x2*y2*y2*y2*y2*x3*y3*y3
        + d*x1*x2*x2*x2*x2*y2*x3*y3*y3 - d*x1*x2*x2*x2*y2*y2*y3*y3*y3 + d*x1*x2*x2*x2*y2*y2*y3
        - d*x1*x2*x2*y2*y2*y2*x3*x3*x3 + d*x1*x2*x2*y2*y2*y2*x3 + d*x1*x2*y2*y2*y2*y2*x3*x3*y3
        - d*y1*x2*x2*x2*x2*y2*x3*x3*y3 - d*y1*x2*x2*x2*y2*y2*x3*x3*x3 + d*y1*x2*x2*x2*y2*y2*x3
        + d*y1*x2*x2*y2*y2*y2*y3*y3*y3 - d*y1*x2*x2*y2*y2*y2*y3 + d*y1*x2*y2*y2*y2*y2*x3*y3*y3))
    (c2 :=
      (-d*d*x1*x1*y1*x2*x2*y2*x3*x3*y3*y3*y3 + d*d*x1*x1*y1*x2*y2*y2*x3*x3*x3*y3*y3
        + d*d*x1*y1*y1*x2*x2*y2*x3*x3*x3*y3*y3 + d*d*x1*y1*y1*x2*y2*y2*x3*x3*y3*y3*y3
        - d*x1*x1*x1*x2*x2*y2*x3*y3*y3 - d*x1*x1*x1*x2*y2*y2*x3*x3*y3
        + d*x1*x1*x1*x2*x3*x3*y3*y3*y3 + d*x1*x1*x1*y2*x3*x3*x3*y3*y3
        + d*x1*x1*y1*x2*x2*y2*x3*x3*y3 - d*x1*x1*y1*x2*y2*y2*x3*y3*y3
        + d*x1*x1*y1*x2*x3*x3*x3*y3*y3 - d*x1*x1*y1*y2*x3*x3*y3*y3*y3
        - d*x1*y1*y1*x2*x2*y2*x3*y3*y3 - d*x1*y1*y1*x2*y2*y2*x3*x3*y3
        + d*x1*y1*y1*x2*x3*x3*y3*y3*y3 + d*x1*y1*y1*y2*x3*x3*x3*y3*y3 + d*x1*x2*x2*y2*x3*y3*y3
        + d*x1*x2*y2*y2*x3*x3*y3 - d*x1*x2*x3*x3*y3*y3*y3 - d*x1*y2*x3*x3*x3*y3*y3
        + d*y1*y1*y1*x2*x2*y2*x3*x3*y3 - d*y1*y1*y1*x2*y2*y2*x3*y3*y3
        + d*y1*y1*y1*x2*x3*x3*x3*y3*y3 - d*y1*y1*y1*y2*x3*x3*y3*y3*y3 - d*y1*x2*x2*y2*x3*x3*y3
        + d*y1*x2*y2*y2*x3*y3*y3 - d*y1*x2*x3*x3*x3*y3*y3 + d*y1*y2*x3*x3*y3*y3*y3
        - x1*x1*x1*x2*x3*x3*y3 - x1*x1*x1*x2*y3*y3*y3 + x1*x1*x1*x2*y3 - x1*x1*x1*y2*x3*x3*x3
        - x1*x1*x1*y2*x3*y3*y3 + x1*x1*x1*y2*x3 - x1*x1*y1*x2*x3*x3*x3 - x1*x1*y1*x2*x3*y3*y3
        + x1*x1*y1*x2*x3 + x1*x1*y1*y2*x3*x3*y3 + x1*x1*y1*y2*y3*y3*y3 - x1*x1*y1*y2*y3
        - x1*y1*y1*x2*x3*x3*y3 - x1*y1*y1*x2*y3*y3*y3 + x1*y1*y1*x2*y3 - x1*y1*y1*y2*x3*x3*x3
        - x1*y1*y1*y2*x3*y3*y3 + x1*y1*y1*y2*x3 + x1*x2*x3*x3*y3 + x1*x2*y3*y3*y3 - x1*x2*y3
        + x1*y2*x3*x3*x3 + x1*y2*x3*y3*y3 - x1*y2*x3 - y1*y1*y1*x2*x3*x3*x3 - y1*y1*y1*x2*x3*y3*y3
        + y1*y1*y1*x2*x3 + y1*y1*y1*y2*x3*x3*y3 + y1*y1*y1*y2*y3*y3*y3 - y1*y1*y1*y2*y3
        + y1*x2*x3*x3*x3 + y1*x2*x3*y3*y3 - y1*x2*x3 - y1*y2*x3*x3*y3 - y1*y2*y3*y3*y3 + y1*y2*y3))
    (c3 :=
      (d*x1*x1*y1*x2*x2*y2*y3 - d*x1*x1*y1*x2*y2*y2*x3 - d*x1*y1*y1*x2*x2*y2*x3
        - d*x1*y1*y1*x2*y2*y2*y3 + x1*x1*x1*x2*x2*x2*y3 + x1*x1*x1*x2*x2*y2*x3
        + x1*x1*x1*x2*y2*y2*y3 - x1*x1*x1*x2*y3 + x1*x1*x1*y2*y2*y2*x3 - x1*x1*x1*y2*x3
        + x1*x1*y1*x2*x2*x2*x3 - x1*x1*y1*x2*x2*y2*y3 + x1*x1*y1*x2*y2*y2*x3 - x1*x1*y1*x2*x3
        - x1*x1*y1*y2*y2*y2*y3 + x1*x1*y1*y2*y3 + x1*y1*y1*x2*x2*x2*y3 + x1*y1*y1*x2*x2*y2*x3
        + x1*y1*y1*x2*y2*y2*y3 - x1*y1*y1*x2*y3 + x1*y1*y1*y2*y2*y2*x3 - x1*y1*y1*y2*x3
        - x1*x2*x2*x2*y3 - x1*x2*x2*y2*x3 - x1*x2*y2*y2*y3 + x1*x2*y3 - x1*y2*y2*y2*x3 + x1*y2*x3
        + y1*y1*y1*x2*x2*x2*x3 - y1*y1*y1*x2*x2*y2*y3 + y1*y1*y1*x2*y2*y2*x3 - y1*y1*y1*x2*x3
        - y1*y1*y1*y2*y2*y2*y3 + y1*y1*y1*y2*y3 - y1*x2*x2*x2*x3 + y1*x2*x2*y2*y3 - y1*x2*y2*y2*x3
        + y1*x2*x3 + y1*y2*y2*y2*y3 - y1*y2*y3))
    (by grind) e1 e2 e3

theorem add_assoc (P1 P2 P3 : Point K) : add (add P1 P2) P3 = add P1 (add P2 P3) := by
  obtain ⟨p12, m12⟩ := denoms_ne_zero P1 P2
  obtain ⟨p23, m23⟩ := denoms_ne_zero P2 P3
  obtain ⟨pl, ml⟩ := denoms_ne_zero (add P1 P2) P3
  obtain ⟨pr, mr⟩ := denoms_ne_zero P1 (add P2 P3)
  have e1 : P1.x * P1.x + P1.y * P1.y - 1 - d * (P1.x * P1.x) * (P1.y * P1.y) = 0 := by
    have := P1.on_curve; grind
  have e2 : P2.x * P2.x + P2.y * P2.y - 1 - d * (P2.x * P2.x) * (P2.y * P2.y) = 0 := by
    have := P2.on_curve; grind
  have e3 : P3.x * P3.x + P3.y * P3.y - 1 - d * (P3.x * P3.x) * (P3.y * P3.y) = 0 := by
    have := P3.on_curve; grind
  have hx12 := div_mul_cancel' (a := P1.x * P2.y + P1.y * P2.x) p12
  have hy12 := div_mul_cancel' (a := P1.y * P2.y - P1.x * P2.x) m12
  have hx23 := div_mul_cancel' (a := P2.x * P3.y + P2.y * P3.x) p23
  have hy23 := div_mul_cancel' (a := P2.y * P3.y - P2.x * P3.x) m23
  have hu := mul_ne_zero' p12 m12
  have hv := mul_ne_zero' p23 m23
  apply Point.ext' <;> simp only [add_x, add_y] at pl ml pr mr ⊢ <;>
  generalize (P1.x * P2.y + P1.y * P2.x) / (1 + d * P1.x * P2.x * P1.y * P2.y) = x12
    at hx12 pl ml pr mr ⊢ <;>
  generalize (P1.y * P2.y - P1.x * P2.x) / (1 - d * P1.x * P2.x * P1.y * P2.y) = y12
    at hy12 pl ml pr mr ⊢ <;>
  generalize (P2.x * P3.y + P2.y * P3.x) / (1 + d * P2.x * P3.x * P2.y * P3.y) = x23
    at hx23 pl ml pr mr ⊢ <;>
  generalize (P2.y * P3.y - P2.x * P3.x) / (1 - d * P2.x * P3.x * P2.y * P3.y) = y23
    at hy23 pl ml pr mr ⊢
  · exact frac_eq pl pr hu hv (by rw [← hx12, ← hy12]; grind) (by rw [← hx12, ← hy12]; grind)
      (by rw [← hx23, ← hy23]; grind) (by rw [← hx23, ← hy23]; grind)
      (assoc_x_key d P1.x P1.y P2.x P2.y P3.x P3.y e1 e2 e3)
  · exact frac_eq ml mr hu hv (by rw [← hx12, ← hy12]; grind) (by rw [← hx12, ← hy12]; grind)
      (by rw [← hx23, ← hy23]; grind) (by rw [← hx23, ← hy23]; grind)
      (assoc_y_key d P1.x P1.y P2.x P2.y P3.x P3.y e1 e2 e3)

theorem add_left_comm (P Q R : Point K) : add P (add Q R) = add Q (add P R) := by
  rw [← add_assoc, add_comm P Q, add_assoc]

theorem add_right_cancel {P Q R : Point K} (h : add P R = add Q R) : P = Q := by
  have := congrArg (fun S => add S (neg R)) h
  simp only [add_assoc, add_neg, add_zero] at this
  exact this

/-- `P + Q = R` is `P = R - Q`. -/
theorem add_eq_iff {P Q R : Point K} : add P Q = R ↔ P = add R (neg Q) := by
  constructor
  · intro h; rw [← h, add_assoc, add_neg, add_zero]
  · intro h; rw [h, add_assoc, add_comm (neg Q), add_neg, add_zero]

/-- The inverse is unique. -/
theorem eq_neg_of_add_eq_zero {P Q : Point K} (h : add P Q = zero) : Q = neg P := by
  apply add_right_cancel (R := P)
  rw [add_comm Q, h, add_comm, add_neg]

/-! ## The point of order 2 -/

/-- `(0, -1)`, of order 2. -/
def tors2 : Point K := ⟨0, -1, by grind⟩

theorem add_tors2 (P : Point K) : add P tors2 = ⟨-P.x, -P.y, by have := P.on_curve; grind⟩ := by
  apply Point.ext' <;> simp only [add_x, add_y, tors2]
  · rw [show P.x * -1 + P.y * 0 = -P.x by grind, show (1 : K) + d * P.x * 0 * P.y * -1 = 1 by grind,
      Field.div_eq_mul_inv, Field.inv_one]; grind
  · rw [show P.y * -1 - P.x * 0 = -P.y by grind, show (1 : K) - d * P.x * 0 * P.y * -1 = 1 by grind,
      Field.div_eq_mul_inv, Field.inv_one]; grind

theorem tors2_add_tors2 : add (tors2 : Point K) tors2 = zero := by
  rw [add_tors2]; apply Point.ext' <;> simp only [tors2, zero] <;> grind

/-- **The points with `2P = O`** are `O` and `(0, -1)`. -/
theorem eq_of_add_self_eq_zero {P : Point K} (h : add P P = zero) : P = zero ∨ P = tors2 := by
  have c := P.on_curve
  obtain ⟨hp, hm⟩ := denoms_ne_zero P P
  have hx := congrArg Point.x h
  have hy := congrArg Point.y h
  simp only [add_x, add_y, zero] at hx hy
  have ex := div_mul_cancel' (a := P.x * P.y + P.y * P.x) hp
  have ey := div_mul_cancel' (a := P.y * P.y - P.x * P.x) hm
  rw [hx] at ex
  rw [hy] at ey
  have h2 := UEdwardsCurve.two_ne_zero (K := K)
  have hxy : P.x * P.y = 0 := by
    have : 2 * (P.x * P.y) = 0 := by grind
    rcases Field.of_mul_eq_zero this with h | h
    · exact absurd h h2
    · exact h
  rcases Field.of_mul_eq_zero hxy with h0 | h0
  · have hyy : (P.y - 1) * (P.y + 1) = 0 := by rw [h0] at c; grind
    rcases Field.of_mul_eq_zero hyy with h1 | h1
    · left; apply Point.ext' <;> simp only [zero] <;> grind
    · right; apply Point.ext' <;> simp only [tors2] <;> grind
  · exfalso; rw [h0] at c ey; grind

theorem eq_add_tors2_comm {P Q : Point K} : P = add Q tors2 ↔ Q = add P tors2 := by
  constructor <;> intro h <;> rw [h, add_assoc, tors2_add_tors2, add_zero]

theorem sq_eq_sq_iff {a b : K} (h : a * a = b * b) : a = b ∨ a = -b := by
  have : (a - b) * (a + b) = 0 := by grind
  rcases Field.of_mul_eq_zero this with e | e
  · left; grind
  · right; grind

/-- **Equal ratios `x/y`**: on a curve whose `d` is not a square, `x2 y1 = x1 y2` exactly when
`P2 = ±P1` (`-P1` read as `P1 + (0, -1)`, the point `(-x1, -y1)`). -/
theorem ratio_eq_iff (P1 P2 : Point K) :
    P2.x * P1.y = P1.x * P2.y ↔ P2 = P1 ∨ P2 = add P1 tors2 := by
  constructor
  · intro h
    have c1 := P1.on_curve
    have c2 := P2.on_curve
    have hns := UEdwardsCurve.d_nonsquare (K := K)
    have k3 : P1.x * P1.x * (P2.y * P2.y) = P2.x * P2.x * (P1.y * P1.y) := by
      rw [show P1.x * P1.x * (P2.y * P2.y) = (P1.x * P2.y) * (P1.x * P2.y) by grind, ← h]; grind
    have k : (P2.y * P2.y - P1.y * P1.y) * (d * (P1.x * P1.x) * (P2.y * P2.y) - 1) = 0 := by grind
    have hyy : P2.y * P2.y = P1.y * P1.y := by
      rcases Field.of_mul_eq_zero k with k | k
      · grind
      · exfalso
        have hM : P1.x * P2.y ≠ 0 := by intro h0; grind
        exact hns _ (sq_div_eq (N := 1) hM (by grind))
    have hd1 : 1 - d * (P1.y * P1.y) ≠ 0 := by
      intro h0
      have hM : P1.y ≠ 0 := by intro h1; rw [h1] at h0; grind
      exact hns _ (sq_div_eq (N := 1) hM (by grind))
    have hxx : P2.x * P2.x = P1.x * P1.x := by
      have e : (P2.x * P2.x - P1.x * P1.x) * (1 - d * (P1.y * P1.y)) = 0 := by grind
      rcases Field.of_mul_eq_zero e with e | e
      · grind
      · exact absurd e hd1
    have h2 := UEdwardsCurve.two_ne_zero (K := K)
    rcases sq_eq_sq_iff hyy with ey | ey <;> rcases sq_eq_sq_iff hxx with ex | ex
    · exact .inl (Point.ext' ex ey)
    · -- `x2 = -x1`, `y2 = y1`: `2 x1 y1 = 0`
      have : 2 * (P1.x * P1.y) = 0 := by rw [ex, ey] at h; grind
      rcases Field.of_mul_eq_zero this with e | e
      · exact absurd e h2
      rcases Field.of_mul_eq_zero e with e | e
      · exact .inl (Point.ext' (by grind) ey)
      · right; rw [add_tors2]; exact Point.ext' ex (by grind)
    · have : 2 * (P1.x * P1.y) = 0 := by rw [ex, ey] at h; grind
      rcases Field.of_mul_eq_zero this with e | e
      · exact absurd e h2
      rcases Field.of_mul_eq_zero e with e | e
      · right; rw [add_tors2]; exact Point.ext' (by grind) ey
      · exact .inl (Point.ext' ex (by grind))
    · right; rw [add_tors2]; exact Point.ext' ex ey
  · rintro (h | h)
    · subst h; grind
    · subst h; rw [add_tors2]; grind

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

theorem smul_add_distrib (n : Nat) (P Q : Point K) :
    smul n (add P Q) = add (smul n P) (smul n Q) := by
  induction n with
  | zero => rw [smul_zero_left, smul_zero_left, smul_zero_left, add_zero]
  | succ n ih =>
    rw [smul_succ, smul_succ, smul_succ, ih, add_assoc, add_assoc, add_left_comm (smul n Q)]

theorem smul_mod_of_smul_eq_zero {l : Nat} {P : Point K} (h : smul l P = zero) (n : Nat) :
    smul n P = smul (n % l) P := by
  conv => lhs; rw [← Nat.div_add_mod n l]
  rw [smul_add, Nat.mul_comm, smul_mul, h, smul_zero, zero_add]

theorem smul_congr_mod {l : Nat} {P : Point K} (h : smul l P = zero) {m n : Nat}
    (hmn : m % l = n % l) : smul m P = smul n P := by
  rw [smul_mod_of_smul_eq_zero h m, smul_mod_of_smul_eq_zero h n, hmn]

theorem smul_two (P : Point K) : smul 2 P = add P P := by
  rw [smul_succ, smul_one]

/-- `[4]P1 = [4]P2` exactly when `2P1 = ±2P2`. -/
theorem smul_four_eq_iff (P1 P2 : Point K) :
    smul 4 P1 = smul 4 P2 ↔
      add P1 P1 = add P2 P2 ∨ add P1 P1 = add (add P2 P2) tors2 := by
  have h4 : ∀ P : Point K, smul 4 P = add (add P P) (add P P) := by
    intro P; rw [show 4 = 2 * 2 from rfl, smul_mul, smul_two, smul_two]
  rw [h4, h4]
  constructor
  · intro h
    have hw : add (add (add P1 P1) (neg (add P2 P2))) (add (add P1 P1) (neg (add P2 P2))) = zero := by
      rw [add_assoc, add_left_comm (neg (add P2 P2)), ← add_assoc, h, ← neg_add, add_neg]
    rcases eq_of_add_self_eq_zero hw with e | e
    · left; rw [add_eq_iff.mp e, zero_add, neg_neg]
    · right; rw [add_eq_iff.mp e, neg_neg, add_comm]
  · rintro (h | h)
    · rw [h]
    · rw [h, add_assoc, add_left_comm tors2, ← add_assoc, tors2_add_tors2, add_zero]

end UEdwards

end Spec.EcGroup
