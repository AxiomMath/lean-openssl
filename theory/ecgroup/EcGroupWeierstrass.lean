module

@[expose] public section

/-!
# The short Weierstrass group law, from scratch

`dbl` and `add` make their tests in the same order as spec/signature/ecdsa's `double` and `add`.
Associativity uses the parabola through `P1, P2, P3`, because the expanded identity is too large
for `grind`.
-/

set_option autoImplicit false

namespace Spec.EcGroup

open Lean.Grind

/-- A short Weierstrass curve `y² = x³ + ax + b` over a field `K`, nonsingular as in SEC 1
§3.1.1.2.1 step 4. -/
class WeierstrassCurve (K : Type) [Field K] where
  a : K
  b : K
  two_ne_zero : (2 : K) ≠ 0
  three_ne_zero : (3 : K) ≠ 0
  disc_ne_zero : 4 * (a * a * a) + 27 * (b * b) ≠ 0

namespace Weierstrass

/-- A point: `O` or an affine pair, on the curve or not (`OnCurve`), as in spec/signature/ecdsa. -/
inductive Point (K : Type) where
  /-- `O`, the point at infinity. -/
  | zero
  /-- An affine point `(x, y)`. -/
  | aff (x y : K)
  deriving DecidableEq

variable {K : Type} [Field K]

/-! ## Field helpers -/

theorem div_eq_of_mul_eq {n c l : K} (hc : c ≠ 0) (h : l * c = n) : n / c = l := by
  have := Field.div_mul_cancel (x := n) hc
  grind

theorem sub_ne_zero_of_ne {x y : K} (h : x ≠ y) : x - y ≠ 0 := by
  intro h'; apply h; grind

/-! ## The polynomial identities

Each takes its quantities as variables, with their definitions as hypotheses, so that `grind`
sees a small problem. -/

/-- The chord through two points of the curve: `f(x) − (λx + ν)²` is
`(x − x1)(x − x2)(x − x3)`. -/
theorem lineRel_chord (a b x1 y1 x2 y2 l : K)
    (h1 : y1 * y1 = x1 * x1 * x1 + a * x1 + b) (h2 : y2 * y2 = x2 * x2 * x2 + a * x2 + b)
    (hx : x1 ≠ x2) (hl : l * (x2 - x1) = y2 - y1) :
    a - 2 * l * (y1 - l * x1) = x1 * x2 + (x1 + x2) * (l * l - x1 - x2) ∧
    b - (y1 - l * x1) * (y1 - l * x1) = -(x1 * x2 * (l * l - x1 - x2)) := by
  have hd : x2 - x1 ≠ 0 := sub_ne_zero_of_ne (Ne.symm hx)
  constructor
  · grind
  · grind

/-- The tangent at a point of the curve: the same, with `x1 = x2`. -/
theorem lineRel_tangent (a b x1 y1 l : K)
    (h1 : y1 * y1 = x1 * x1 * x1 + a * x1 + b) (hl : l * (2 * y1) = 3 * x1 * x1 + a) :
    a - 2 * l * (y1 - l * x1) = x1 * x1 + (x1 + x1) * (l * l - x1 - x1) ∧
    b - (y1 - l * x1) * (y1 - l * x1) = -(x1 * x1 * (l * l - x1 - x1)) := by
  constructor
  · grind
  · grind

/-- The third point of a line `y = λx + ν` that meets the curve at `x1, x2,
x3` is on the curve. -/
theorem onCurve_of_lineRel (a b x1 x2 l nu : K)
    (e1 : a - 2 * l * nu = x1 * x2 + (x1 + x2) * (l * l - x1 - x2))
    (e0 : b - nu * nu = -(x1 * x2 * (l * l - x1 - x2))) :
    (l * (x1 - (l * l - x1 - x2)) - (l * x1 + nu)) * (l * (x1 - (l * l - x1 - x2)) - (l * x1 + nu))
      = (l * l - x1 - x2) * (l * l - x1 - x2) * (l * l - x1 - x2) + a * (l * l - x1 - x2) + b := by
  grind

/-- A line meeting the curve twice at `x2` is the tangent there. -/
theorem tangent_of_lineRel (a x1 x2 l nu : K)
    (e1 : a - 2 * l * nu = x1 * x2 + (x1 + x2) * x2) (e2 : l * l = x1 + x2 + x2) :
    l * (2 * (l * x2 + nu)) = 3 * x2 * x2 + a := by
  grind

/-- A quadratic with three distinct roots is zero. -/
theorem quad_zero (r2 r1 r0 x1 x2 x3 : K) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (e1 : r2 * x1 * x1 + r1 * x1 + r0 = 0) (e2 : r2 * x2 * x2 + r1 * x2 + r0 = 0)
    (e3 : r2 * x3 * x3 + r1 * x3 + r0 = 0) : r2 = 0 ∧ r1 = 0 ∧ r0 = 0 := by
  have d12 := sub_ne_zero_of_ne h12
  have d13 := sub_ne_zero_of_ne h13
  have d23 := sub_ne_zero_of_ne h23
  have hr2 : r2 = 0 := by grind
  refine ⟨hr2, ?_, ?_⟩ <;> grind

/-- A quadratic with a double root and another root is zero. -/
theorem quad_zero' (r2 r1 r0 x1 x3 : K) (h13 : x1 ≠ x3)
    (e1 : r2 * x1 * x1 + r1 * x1 + r0 = 0) (e2 : 2 * r2 * x1 + r1 = 0)
    (e3 : r2 * x3 * x3 + r1 * x3 + r0 = 0) : r2 = 0 ∧ r1 = 0 ∧ r0 = 0 := by
  have d13 := sub_ne_zero_of_ne h13
  have hr2 : r2 = 0 := by grind
  refine ⟨hr2, ?_, ?_⟩ <;> grind

/-- The cubic `f(x) − (λx + ν)²` of a chord or tangent, factored. -/
theorem cubic_eval (a b x1 x2 l nu X : K)
    (e1 : a - 2 * l * nu = x1 * x2 + (x1 + x2) * (l * l - x1 - x2))
    (e0 : b - nu * nu = -(x1 * x2 * (l * l - x1 - x2))) :
    X * X * X + a * X + b - (l * X + nu) * (l * X + nu)
      = (X - x1) * (X - x2) * (X - (l * l - x1 - x2)) := by
  grind

/-- `q(X)² − f(X) − c2² (X − x1)(X − x2)(X − x3)(X − w)` is the quadratic
`r2 X² + r1 X + r0`, once the `X³` coefficients agree (`e3`). -/
theorem quartic_eval (a b x1 x2 x3 c2 c1 c0 w X : K)
    (e3 : 2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x2 + x3 + w))) :
    (c1 * c1 + 2 * c2 * c0 - c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w)) * X * X
      + (2 * c1 * c0 - a + c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w)) * X
      + (c0 * c0 - b - c2 * c2 * (x1 * x2 * x3 * w))
    = (c2 * X * X + c1 * X + c0) * (c2 * X * X + c1 * X + c0) - (X * X * X + a * X + b)
      - c2 * c2 * ((X - x1) * (X - x2) * (X - x3) * (X - w)) := by
  grind

/-- The derivative of `quartic_eval` at a double root `x1 = x2`. -/
theorem quartic_deriv (a x1 x3 c2 c1 c0 w : K)
    (e3 : 2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x1 + x3 + w))) :
    2 * (c1 * c1 + 2 * c2 * c0 - c2 * c2 * (x1 * x1 + x1 * x3 + x1 * w + x1 * x3 + x1 * w + x3 * w)) * x1
      + (2 * c1 * c0 - a + c2 * c2 * (x1 * x1 * x3 + x1 * x1 * w + x1 * x3 * w + x1 * x3 * w))
    = 2 * (c2 * x1 * x1 + c1 * x1 + c0) * (2 * c2 * x1 + c1) - (3 * x1 * x1 + a) := by
  grind

theorem eq_of_sub_eq_zero' {u v : K} (h : u - v = 0) : u = v := by grind

theorem eq_neg_of_add_eq_zero' {u v : K} (h : u + v = 0) : u = -v := by grind

/-- `q(X)² − f(X) − c2² (X − x1)(X − x2)(X − x3)(X − w)` vanishes at a root of
`q² − f` among `x1, x2, x3`. -/
theorem quartic_root (a b x1 x2 x3 c2 c1 c0 w X : K)
    (hX : (c2 * X * X + c1 * X + c0) * (c2 * X * X + c1 * X + c0) = X * X * X + a * X + b)
    (h : X = x1 ∨ X = x2 ∨ X = x3) :
    (c2 * X * X + c1 * X + c0) * (c2 * X * X + c1 * X + c0) - (X * X * X + a * X + b)
      - c2 * c2 * ((X - x1) * (X - x2) * (X - x3) * (X - w)) = 0 := by
  rcases h with rfl | rfl | rfl <;> grind

/-! ### The parabola identities

`l1` is the slope of the line through `P1` and `P2`, and `L` that of the line through `P1 + P2`
and `P3`. -/

/-- `P1 + P2 = (x4, y4)` lies on the line of slope `L` through `P3`. -/
theorem parabola_on_line (x1 y1 x2 x3 y3 c2 c1 c0 w l1 x4 y4 L : K)
    (hy1 : y1 = c2 * x1 * x1 + c1 * x1 + c0) (hy3 : y3 = c2 * x3 * x3 + c1 * x3 + c0)
    (e3 : 2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x2 + x3 + w)))
    (e2 : c1 * c1 + 2 * c2 * c0 = c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w))
    (hl1 : l1 = c1 + c2 * (x1 + x2)) (hx4 : x4 = l1 * l1 - x1 - x2) (hy4 : y4 = l1 * (x1 - x4) - y1)
    (hL : L = c1 + c2 * (x3 + w)) :
    y4 = L * (x4 - x3) + y3 := by
  subst hy1 hy3 hl1 hx4 hy4 hL
  grind

/-- The third point of the line of slope `L` through `P1 + P2` and `P3` has
`x = w`. -/
theorem parabola_x (x1 x2 x3 c2 c1 w l1 x4 L : K)
    (e3 : 2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x2 + x3 + w)))
    (hl1 : l1 = c1 + c2 * (x1 + x2)) (hx4 : x4 = l1 * l1 - x1 - x2)
    (hL : L = c1 + c2 * (x3 + w)) :
    L * L - x4 - x3 = w := by
  subst hl1 hx4 hL
  grind

/-- ... and `y = −q(w)`. -/
theorem parabola_y (x3 y3 c2 c1 c0 w x4 y4 L : K)
    (hy3 : y3 = c2 * x3 * x3 + c1 * x3 + c0) (hL : L = c1 + c2 * (x3 + w))
    (h : y4 = L * (x4 - x3) + y3) :
    L * (x4 - w) - y4 = -(c2 * w * w + c1 * w + c0) := by
  subst hy3 hL h
  grind

/-- When `P1 + P2 = P3`, the line of slope `L` is the tangent at `P3`. -/
theorem parabola_tangent3 (a x1 x2 x3 y3 c2 c1 c0 w l1 x4 L : K)
    (hy3 : y3 = c2 * x3 * x3 + c1 * x3 + c0)
    (e3 : 2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x2 + x3 + w)))
    (e2 : c1 * c1 + 2 * c2 * c0 = c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w))
    (e1 : 2 * c1 * c0 - a = -(c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w)))
    (hl1 : l1 = c1 + c2 * (x1 + x2)) (hx4 : x4 = l1 * l1 - x1 - x2)
    (hL : L = c1 + c2 * (x3 + w)) (h : x4 = x3) :
    L * (2 * y3) = 3 * x3 * x3 + a := by
  subst hy3 hl1 hL
  subst hx4
  grind

/-- When `P1 = P2`, the line of slope `l1` is the tangent at `P1`. -/
theorem parabola_tangent1 (a x1 y1 x3 c2 c1 c0 w : K)
    (hy1 : y1 = c2 * x1 * x1 + c1 * x1 + c0)
    (e3 : 2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x1 + x3 + w)))
    (e2 : c1 * c1 + 2 * c2 * c0 = c2 * c2 * (x1 * x1 + x1 * x3 + x1 * w + x1 * x3 + x1 * w + x3 * w))
    (e1 : 2 * c1 * c0 - a = -(c2 * c2 * (x1 * x1 * x3 + x1 * x1 * w + x1 * x3 * w + x1 * x3 * w))) :
    (c1 + c2 * (x1 + x1)) * (2 * y1) = 3 * x1 * x1 + a := by
  subst hy1
  grind

/-! ## Points and the group law -/

/-- `−P = (x, −y)`. -/
def neg : Point K → Point K
  | .zero => .zero
  | .aff x y => .aff x (-y)

/-- The sum of `(x1, y1)` and a point with abscissa `x2` along a line of slope `λ`. -/
def lineAdd (l x1 y1 x2 : K) : Point K :=
  .aff (l * l - x1 - x2) (l * (x1 - (l * l - x1 - x2)) - y1)

@[simp] theorem neg_zero : neg (.zero : Point K) = .zero := rfl

@[simp] theorem neg_neg (P : Point K) : neg (neg P) = P := by
  cases P with
  | zero => rfl
  | aff x y => simp only [neg, Point.aff.injEq]; constructor <;> grind

theorem lineAdd_neg (l x1 y1 x2 : K) :
    lineAdd (-l) x1 (-y1) x2 = neg (lineAdd l x1 y1 x2) := by
  simp only [lineAdd, neg, Point.aff.injEq]
  constructor <;> grind

theorem neg_zero' : (-0 : K) = 0 := by grind

variable [WeierstrassCurve K]

open WeierstrassCurve (a b)

/-- The curve equation `y² = x³ + ax + b`; `O` is on the curve. -/
def OnCurve : Point K → Prop
  | .zero => True
  | .aff x y => y * y = x * x * x + a * x + b

theorem onCurve_neg {P : Point K} (h : OnCurve P) : OnCurve (neg P) := by
  cases P <;> simp_all [OnCurve, neg]; grind

theorem eq_zero_of_eq_neg {y : K} (h : y = -y) : y = 0 := by
  have := WeierstrassCurve.two_ne_zero (K := K)
  have : 2 * y = 0 := by grind
  rcases Field.of_mul_eq_zero this with h | h
  · contradiction
  · exact h

/-- Two points of the curve with the same abscissa are equal or opposite. -/
theorem y_eq_or_eq_neg {x y1 y2 : K} (h1 : OnCurve (.aff x y1)) (h2 : OnCurve (.aff x y2)) :
    y1 = y2 ∨ y1 = -y2 := by
  simp only [OnCurve] at h1 h2
  have : (y1 - y2) * (y1 + y2) = 0 := by grind
  rcases Field.of_mul_eq_zero this with h | h
  · left; grind
  · right; grind

/-- No point of the curve is singular. -/
theorem tangent_ne_zero {x : K} (h : OnCurve (.aff x 0)) : 3 * x * x + a ≠ 0 := by
  simp only [OnCurve] at h
  intro h'
  have h3 := WeierstrassCurve.three_ne_zero (K := K)
  have hd := WeierstrassCurve.disc_ne_zero (K := K)
  apply hd
  have ha : a = -(3 * x * x) := by grind
  have hb : b = 2 * x * x * x := by grind
  rw [hb, ha]
  grind

/-- The sum along a chord or tangent is on the curve. -/
theorem onCurve_lineAdd {x1 y1 x2 l : K}
    (e1 : a - 2 * l * (y1 - l * x1) = x1 * x2 + (x1 + x2) * (l * l - x1 - x2))
    (e0 : b - (y1 - l * x1) * (y1 - l * x1) = -(x1 * x2 * (l * l - x1 - x2))) :
    OnCurve (lineAdd l x1 y1 x2) := by
  have := onCurve_of_lineRel a b x1 x2 l (y1 - l * x1) e1 e0
  simp only [OnCurve, lineAdd]
  grind

theorem two_mul_ne_zero {y : K} (hy : y ≠ 0) : 2 * y ≠ 0 := by
  have h2 := WeierstrassCurve.two_ne_zero (K := K)
  intro h0; rcases Field.of_mul_eq_zero h0 with h0 | h0 <;> contradiction

variable [DecidableEq K]

/-- Doubling: the tangent `λ = (3x² + a) / 2y`, and `O` when `y = 0`. -/
def dbl : Point K → Point K
  | .zero => .zero
  | .aff x y => if y = 0 then .zero else lineAdd ((3 * x * x + a) / (2 * y)) x y x

/-- The chord-and-tangent rule (SEC 1 §2.2.1). -/
def add : Point K → Point K → Point K
  | .zero, q => q
  | .aff x y, .zero => .aff x y
  | .aff x1 y1, .aff x2 y2 =>
    if x1 = x2 then (if y1 = y2 then dbl (.aff x1 y1) else .zero)
    else lineAdd ((y2 - y1) / (x2 - x1)) x1 y1 x2

@[simp] theorem zero_add (P : Point K) : add .zero P = P := by cases P <;> rfl

@[simp] theorem add_zero (P : Point K) : add P .zero = P := by cases P <;> rfl

theorem add_aff_of_ne {x1 y1 x2 y2 : K} (h : x1 ≠ x2) :
    add (.aff x1 y1) (.aff x2 y2) = lineAdd ((y2 - y1) / (x2 - x1)) x1 y1 x2 := by
  simp [add, h]

theorem add_self (x y : K) : add (.aff x y) (.aff x y) = dbl (.aff x y) := by
  simp [add]

theorem add_aff_of_ne_y {x y1 y2 : K} (h : y1 ≠ y2) : add (.aff x y1) (.aff x y2) = .zero := by
  simp [add, h]

theorem dbl_of_ne {x y : K} (h : y ≠ 0) :
    dbl (.aff x y) = lineAdd ((3 * x * x + a) / (2 * y)) x y x := by
  simp [dbl, h]

@[simp] theorem add_neg (P : Point K) : add P (neg P) = .zero := by
  cases P with
  | zero => rfl
  | aff x y =>
    by_cases h : y = -y
    · show add (.aff x y) (.aff x (-y)) = .zero
      rw [← h, add_self]; simp [dbl, eq_zero_of_eq_neg h]
    · exact add_aff_of_ne_y h

theorem dbl_neg (P : Point K) : dbl (neg P) = neg (dbl P) := by
  cases P with
  | zero => rfl
  | aff x y =>
    by_cases hy : y = 0
    · subst hy
      show dbl (.aff x (-0)) = neg (dbl (.aff x 0))
      rw [neg_zero']; simp [dbl]
    · have hy' : -y ≠ 0 := by intro h; apply hy; grind
      show dbl (.aff x (-y)) = neg (dbl (.aff x y))
      rw [dbl_of_ne hy, dbl_of_ne hy']
      have h2 := WeierstrassCurve.two_ne_zero (K := K)
      have : (3 * x * x + a) / (2 * -y) = -((3 * x * x + a) / (2 * y)) := by
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv,
          show 2 * -y = -(2 * y) by grind, Field.inv_neg]
        grind
      rw [this, lineAdd_neg]

theorem neg_add (P Q : Point K) : neg (add P Q) = add (neg P) (neg Q) := by
  cases P with
  | zero => simp
  | aff x1 y1 =>
    cases Q with
    | zero => rfl
    | aff x2 y2 =>
      show neg (add (.aff x1 y1) (.aff x2 y2)) = add (.aff x1 (-y1)) (.aff x2 (-y2))
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = y2
        · subst hy; rw [add_self, add_self]; exact (dbl_neg (.aff x1 y1)).symm
        · have : -y1 ≠ -y2 := by intro h; apply hy; grind
          rw [add_aff_of_ne_y hy, add_aff_of_ne_y this]; rfl
      · rw [add_aff_of_ne hx, add_aff_of_ne hx]
        rw [show (-y2 - -y1) / (x2 - x1) = -((y2 - y1) / (x2 - x1)) by
          rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind, lineAdd_neg]

theorem add_comm (P Q : Point K) : add P Q = add Q P := by
  cases P with
  | zero => simp
  | aff x1 y1 =>
    cases Q with
    | zero => simp
    | aff x2 y2 =>
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = y2
        · subst hy; rfl
        · rw [add_aff_of_ne_y hy, add_aff_of_ne_y (Ne.symm hy)]
      · have hx' : x2 ≠ x1 := fun h => hx h.symm
        rw [add_aff_of_ne hx, add_aff_of_ne hx']
        have hd := sub_ne_zero_of_ne hx'
        generalize hl : (y2 - y1) / (x2 - x1) = l
        have hlm : l * (x2 - x1) = y2 - y1 := by rw [← hl]; exact Field.div_mul_cancel hd
        have : (y1 - y2) / (x1 - x2) = l := by
          apply div_eq_of_mul_eq (sub_ne_zero_of_ne hx); grind
        rw [this]
        simp only [lineAdd, Point.aff.injEq]
        constructor <;> grind

theorem onCurve_dbl {P : Point K} (h : OnCurve P) : OnCurve (dbl P) := by
  cases P with
  | zero => trivial
  | aff x y =>
    by_cases hy : y = 0
    · simp [dbl, hy, OnCurve]
    · rw [dbl_of_ne hy]
      generalize hl : (3 * x * x + a) / (2 * y) = l
      have hlm : l * (2 * y) = 3 * x * x + a := by
        rw [← hl]; exact Field.div_mul_cancel (two_mul_ne_zero hy)
      obtain ⟨e1, e0⟩ := lineRel_tangent a b x y l h hlm
      exact onCurve_lineAdd e1 e0

/-- Closure: the sum of two points of the curve is on the curve. -/
theorem onCurve_add {P Q : Point K} (hP : OnCurve P) (hQ : OnCurve Q) : OnCurve (add P Q) := by
  cases P with
  | zero => simpa
  | aff x1 y1 =>
    cases Q with
    | zero => simpa
    | aff x2 y2 =>
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = y2
        · subst hy; rw [add_self]; exact onCurve_dbl hP
        · rw [add_aff_of_ne_y hy]; trivial
      · rw [add_aff_of_ne hx]
        have hd := sub_ne_zero_of_ne (Ne.symm hx)
        generalize hl : (y2 - y1) / (x2 - x1) = l
        have hlm : l * (x2 - x1) = y2 - y1 := by rw [← hl]; exact Field.div_mul_cancel hd
        obtain ⟨e1, e0⟩ := lineRel_chord a b x1 y1 x2 y2 l hP hQ hx hlm
        exact onCurve_lineAdd e1 e0

/-! ## Cancellation: `(P + Q) + (−Q) = P` -/

/-- SEC 1 §2.2.1's rules undo each other. -/
theorem add_neg_cancel {P Q : Point K} (hP : OnCurve P) (hQ : OnCurve Q) :
    add (add P Q) (neg Q) = P := by
  cases P with
  | zero => simp
  | aff x1 y1 =>
    cases Q with
    | zero => rfl
    | aff x2 y2 =>
      show add (add (.aff x1 y1) (.aff x2 y2)) (.aff x2 (-y2)) = .aff x1 y1
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = y2
        · subst hy
          rw [add_self]
          by_cases hy0 : y1 = 0
          · subst hy0; simp only [dbl, ite_true, zero_add]; rw [neg_zero']
          · rw [dbl_of_ne hy0]
            generalize hl : (3 * x1 * x1 + a) / (2 * y1) = l
            have hlm : l * (2 * y1) = 3 * x1 * x1 + a := by
              rw [← hl]; exact Field.div_mul_cancel (two_mul_ne_zero hy0)
            unfold lineAdd
            by_cases h4 : l * l - x1 - x1 = x1
            · have hy4 : l * (x1 - (l * l - x1 - x1)) - y1 = -y1 := by rw [h4]; grind
              have hny : -y1 ≠ 0 := by intro h; apply hy0; grind
              rw [hy4, h4, add_self, dbl_of_ne hny,
                div_eq_of_mul_eq (two_mul_ne_zero hny) (l := -l) (by grind)]
              simp only [lineAdd, Point.aff.injEq]
              constructor <;> grind
            · rw [add_aff_of_ne h4,
                div_eq_of_mul_eq (sub_ne_zero_of_ne (Ne.symm h4)) (l := -l) (by grind)]
              simp only [lineAdd, Point.aff.injEq]
              constructor <;> grind
        · have : y1 = -y2 := (y_eq_or_eq_neg hP hQ).resolve_left hy
          rw [add_aff_of_ne_y hy, zero_add, this]
      · rw [add_aff_of_ne hx]
        have hd := sub_ne_zero_of_ne (Ne.symm hx)
        generalize hl : (y2 - y1) / (x2 - x1) = l
        have hlm : l * (x2 - x1) = y2 - y1 := by rw [← hl]; exact Field.div_mul_cancel hd
        unfold lineAdd
        by_cases h4 : l * l - x1 - x2 = x2
        · have hy4 : l * (x1 - (l * l - x1 - x2)) - y1 = -y2 := by rw [h4]; grind
          obtain ⟨e1, _⟩ := lineRel_chord a b x1 y1 x2 y2 l hP hQ hx hlm
          have ht := tangent_of_lineRel a x1 x2 l (y1 - l * x1) (by rw [h4] at e1; exact e1)
            (by grind)
          have hy2 : y2 ≠ 0 := by
            intro h0
            apply tangent_ne_zero (h0 ▸ hQ : OnCurve (.aff x2 0))
            rw [← ht]; grind
          have hny : -y2 ≠ 0 := by intro h; apply hy2; grind
          rw [hy4, h4, add_self, dbl_of_ne hny,
            div_eq_of_mul_eq (two_mul_ne_zero hny) (l := -l) (by grind)]
          simp only [lineAdd, Point.aff.injEq]
          constructor <;> grind
        · rw [add_aff_of_ne h4,
            div_eq_of_mul_eq (sub_ne_zero_of_ne (Ne.symm h4)) (l := -l) (by grind)]
          simp only [lineAdd, Point.aff.injEq]
          constructor <;> grind

/-- Cancellation: `P + R = Q + R` implies `P = Q`. -/
theorem add_right_cancel {P Q R : Point K} (hP : OnCurve P) (hQ : OnCurve Q) (hR : OnCurve R)
    (h : add P R = add Q R) : P = Q := by
  rw [← add_neg_cancel hP hR, h, add_neg_cancel hQ hR]

/-! ## The parabola through three points -/

/-- The core of associativity: if `q` passes through `P1, P2, P3` and `w` is the fourth root of
`q² − f`, then `(P1 + P2) + P3 = (w, −q(w))`. -/
theorem add_add_of_parabola {x1 y1 x2 y2 x3 y3 c2 c1 c0 w : K}
    (hy1 : y1 = c2 * x1 * x1 + c1 * x1 + c0) (hy2 : y2 = c2 * x2 * x2 + c1 * x2 + c0)
    (hy3 : y3 = c2 * x3 * x3 + c1 * x3 + c0)
    (e3 : 2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x2 + x3 + w)))
    (e2 : c1 * c1 + 2 * c2 * c0 = c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w))
    (e1 : 2 * c1 * c0 - a = -(c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w)))
    (h12 : Point.aff x2 y2 ≠ neg (.aff x1 y1))
    (h3 : add (.aff x1 y1) (.aff x2 y2) ≠ neg (.aff x3 y3)) :
    add (add (.aff x1 y1) (.aff x2 y2)) (.aff x3 y3) = .aff w (-(c2 * w * w + c1 * w + c0)) := by
  have hS : add (.aff x1 y1) (.aff x2 y2) = lineAdd (c1 + c2 * (x1 + x2)) x1 y1 x2 := by
    by_cases hx : x1 = x2
    · subst hx
      have hy : y1 = y2 := by rw [hy1, hy2]
      subst hy
      have hy0 : y1 ≠ 0 := by
        intro h0; apply h12; subst h0; simp only [neg]; rw [neg_zero']
      rw [add_self, dbl_of_ne hy0, div_eq_of_mul_eq (two_mul_ne_zero hy0)
        (parabola_tangent1 a x1 y1 x3 c2 c1 c0 w hy1 e3 e2 e1)]
    · rw [add_aff_of_ne hx, div_eq_of_mul_eq (sub_ne_zero_of_ne (Ne.symm hx)) (l := c1 + c2 * (x1 + x2))
        (by rw [hy1, hy2]; grind)]
  rw [hS] at h3 ⊢
  generalize hl1 : c1 + c2 * (x1 + x2) = l1 at h3 ⊢
  unfold lineAdd at h3 ⊢
  generalize hx4 : l1 * l1 - x1 - x2 = x4 at h3 ⊢
  generalize hy4 : l1 * (x1 - x4) - y1 = y4 at h3 ⊢
  have C1 := parabola_on_line x1 y1 x2 x3 y3 c2 c1 c0 w l1 x4 y4 (c1 + c2 * (x3 + w))
    hy1 hy3 e3 e2 hl1.symm hx4.symm hy4.symm rfl
  have hT := parabola_tangent3 a x1 x2 x3 y3 c2 c1 c0 w l1 x4 (c1 + c2 * (x3 + w))
    hy3 e3 e2 e1 hl1.symm hx4.symm rfl
  generalize hL : c1 + c2 * (x3 + w) = L at C1 hT
  have hX := parabola_x x1 x2 x3 c2 c1 w l1 x4 L e3 hl1.symm hx4.symm hL.symm
  have hY := parabola_y x3 y3 c2 c1 c0 w x4 y4 L hy3 hL.symm C1
  have hfin : lineAdd L x4 y4 x3 = .aff w (-(c2 * w * w + c1 * w + c0)) := by
    simp only [lineAdd, Point.aff.injEq]; rw [hX]; exact ⟨rfl, hY⟩
  by_cases hx : x4 = x3
  · have hy : y4 = y3 := by rw [C1, hx]; grind
    have hT' := hT hx
    subst hx hy
    have hy0 : y4 ≠ 0 := by
      intro h0; apply h3; subst h0; simp only [neg]; rw [neg_zero']
    rw [add_self, dbl_of_ne hy0, div_eq_of_mul_eq (two_mul_ne_zero hy0) hT']
    exact hfin
  · rw [add_aff_of_ne hx, div_eq_of_mul_eq (sub_ne_zero_of_ne (Ne.symm hx)) (l := L)
      (by rw [C1]; grind)]
    exact hfin

/-- The parabola through three points with distinct abscissae, when they are
not on a line (`P1 + P2 ≠ −P3`). -/
theorem parabola_of_three {x1 y1 x2 y2 x3 y3 : K} (h1 : OnCurve (.aff x1 y1))
    (h2 : OnCurve (.aff x2 y2)) (h3 : OnCurve (.aff x3 y3))
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hn : add (.aff x1 y1) (.aff x2 y2) ≠ neg (.aff x3 y3)) :
    ∃ c2 c1 c0 w : K, y1 = c2 * x1 * x1 + c1 * x1 + c0 ∧ y2 = c2 * x2 * x2 + c1 * x2 + c0 ∧
      y3 = c2 * x3 * x3 + c1 * x3 + c0 ∧
      2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x2 + x3 + w)) ∧
      c1 * c1 + 2 * c2 * c0 = c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w) ∧
      2 * c1 * c0 - a = -(c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w)) := by
  have hd := sub_ne_zero_of_ne (Ne.symm h12)
  obtain ⟨l, hlm⟩ : ∃ l, l * (x2 - x1) = y2 - y1 := ⟨_, Field.div_mul_cancel hd⟩
  have hS : add (.aff x1 y1) (.aff x2 y2) = lineAdd l x1 y1 x2 := by
    rw [add_aff_of_ne h12, div_eq_of_mul_eq hd hlm]
  have hd3 : (x3 - x1) * (x3 - x2) ≠ 0 := by
    intro h0
    rcases Field.of_mul_eq_zero h0 with h0 | h0
    · exact sub_ne_zero_of_ne (Ne.symm h13) h0
    · exact sub_ne_zero_of_ne (Ne.symm h23) h0
  obtain ⟨c2, hc⟩ : ∃ c2, c2 * ((x3 - x1) * (x3 - x2)) = y3 - y1 - l * (x3 - x1) :=
    ⟨_, Field.div_mul_cancel hd3⟩
  have hc2 : c2 ≠ 0 := by
    intro hc0
    subst hc0
    obtain ⟨e1, e0⟩ := lineRel_chord a b x1 y1 x2 y2 l h1 h2 h12 hlm
    have hcub := cubic_eval a b x1 x2 l (y1 - l * x1) x3 e1 e0
    have hz : (x3 - x1) * (x3 - x2) * (x3 - (l * l - x1 - x2)) = 0 := by
      simp only [OnCurve] at h3; rw [← hcub]; grind
    rcases Field.of_mul_eq_zero hz with hz | hz
    · exact hd3 hz
    · apply hn
      rw [hS]
      simp only [lineAdd, neg, Point.aff.injEq]
      constructor <;> grind
  have hc22 : c2 * c2 ≠ 0 := by
    intro h0; rcases Field.of_mul_eq_zero h0 with h0 | h0 <;> exact hc2 h0
  obtain ⟨u, hu⟩ : ∃ u, u * (c2 * c2) = 1 - 2 * c2 * (l - c2 * (x1 + x2)) :=
    ⟨_, Field.div_mul_cancel hc22⟩
  refine ⟨c2, l - c2 * (x1 + x2), y1 - l * x1 + c2 * x1 * x2, u - (x1 + x2 + x3), ?_⟩
  have hq1 : y1 = c2 * x1 * x1 + (l - c2 * (x1 + x2)) * x1 + (y1 - l * x1 + c2 * x1 * x2) := by
    grind
  have hq2 : y2 = c2 * x2 * x2 + (l - c2 * (x1 + x2)) * x2 + (y1 - l * x1 + c2 * x1 * x2) := by
    grind
  have hq3 : y3 = c2 * x3 * x3 + (l - c2 * (x1 + x2)) * x3 + (y1 - l * x1 + c2 * x1 * x2) := by
    grind
  generalize l - c2 * (x1 + x2) = c1 at hq1 hq2 hq3 hu
  generalize y1 - l * x1 + c2 * x1 * x2 = c0 at hq1 hq2 hq3
  have he3 : 2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x2 + x3 + (u - (x1 + x2 + x3)))) := by grind
  generalize u - (x1 + x2 + x3) = w at he3
  have r : ∀ X, OnCurve (.aff X (c2 * X * X + c1 * X + c0)) → (X = x1 ∨ X = x2 ∨ X = x3) →
      (c1 * c1 + 2 * c2 * c0 - c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w)) * X * X
      + (2 * c1 * c0 - a + c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w)) * X
      + (c0 * c0 - b - c2 * c2 * (x1 * x2 * x3 * w)) = 0 := by
    intro X hX hX'
    rw [quartic_eval a b x1 x2 x3 c2 c1 c0 w X he3]
    exact quartic_root a b x1 x2 x3 c2 c1 c0 w X hX hX'
  obtain ⟨r2, r1, _⟩ := quad_zero _ _ _ x1 x2 x3 h12 h13 h23 (r x1 (hq1 ▸ h1) (.inl rfl))
    (r x2 (hq2 ▸ h2) (.inr (.inl rfl))) (r x3 (hq3 ▸ h3) (.inr (.inr rfl)))
  exact ⟨hq1, hq2, hq3, he3, eq_of_sub_eq_zero' r2, eq_neg_of_add_eq_zero' (by rw [← r1])⟩

/-- The parabola tangent to the curve at `P1` (`y1 ≠ 0`) through `P3`, when the
tangent does not pass through `P3` (`2 P1 ≠ −P3`). -/
theorem parabola_of_tangent {x1 y1 x3 y3 : K} (h1 : OnCurve (.aff x1 y1))
    (h3 : OnCurve (.aff x3 y3)) (hy0 : y1 ≠ 0) (h13 : x1 ≠ x3)
    (hn : add (.aff x1 y1) (.aff x1 y1) ≠ neg (.aff x3 y3)) :
    ∃ c2 c1 c0 w : K, y1 = c2 * x1 * x1 + c1 * x1 + c0 ∧ y3 = c2 * x3 * x3 + c1 * x3 + c0 ∧
      2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x1 + x3 + w)) ∧
      c1 * c1 + 2 * c2 * c0 = c2 * c2 * (x1 * x1 + x1 * x3 + x1 * w + x1 * x3 + x1 * w + x3 * w) ∧
      2 * c1 * c0 - a = -(c2 * c2 * (x1 * x1 * x3 + x1 * x1 * w + x1 * x3 * w + x1 * x3 * w)) := by
  have hd := two_mul_ne_zero hy0
  obtain ⟨l, hlm⟩ : ∃ l, l * (2 * y1) = 3 * x1 * x1 + a := ⟨_, Field.div_mul_cancel hd⟩
  have hS : add (.aff x1 y1) (.aff x1 y1) = lineAdd l x1 y1 x1 := by
    rw [add_self, dbl_of_ne hy0, div_eq_of_mul_eq hd hlm]
  have hd13 := sub_ne_zero_of_ne (Ne.symm h13)
  have hd3 : (x3 - x1) * (x3 - x1) ≠ 0 := by
    intro h0
    rcases Field.of_mul_eq_zero h0 with h0 | h0 <;> exact hd13 h0
  obtain ⟨c2, hc⟩ : ∃ c2, c2 * ((x3 - x1) * (x3 - x1)) = y3 - y1 - l * (x3 - x1) :=
    ⟨_, Field.div_mul_cancel hd3⟩
  have hc2 : c2 ≠ 0 := by
    intro hc0
    subst hc0
    obtain ⟨e1, e0⟩ := lineRel_tangent a b x1 y1 l h1 hlm
    have hcub := cubic_eval a b x1 x1 l (y1 - l * x1) x3 e1 e0
    have hz : (x3 - x1) * (x3 - x1) * (x3 - (l * l - x1 - x1)) = 0 := by
      simp only [OnCurve] at h3; rw [← hcub]; grind
    rcases Field.of_mul_eq_zero hz with hz | hz
    · exact hd3 hz
    · apply hn
      rw [hS]
      simp only [lineAdd, neg, Point.aff.injEq]
      constructor <;> grind
  have hc22 : c2 * c2 ≠ 0 := by
    intro h0; rcases Field.of_mul_eq_zero h0 with h0 | h0 <;> exact hc2 h0
  obtain ⟨u, hu⟩ : ∃ u, u * (c2 * c2) = 1 - 2 * c2 * (l - c2 * (x1 + x1)) :=
    ⟨_, Field.div_mul_cancel hc22⟩
  refine ⟨c2, l - c2 * (x1 + x1), y1 - l * x1 + c2 * x1 * x1, u - (x1 + x1 + x3), ?_⟩
  have hq1 : y1 = c2 * x1 * x1 + (l - c2 * (x1 + x1)) * x1 + (y1 - l * x1 + c2 * x1 * x1) := by
    grind
  have hq3 : y3 = c2 * x3 * x3 + (l - c2 * (x1 + x1)) * x3 + (y1 - l * x1 + c2 * x1 * x1) := by
    grind
  have hl : 2 * c2 * x1 + (l - c2 * (x1 + x1)) = l := by grind
  generalize l - c2 * (x1 + x1) = c1 at hq1 hq3 hu hl
  generalize y1 - l * x1 + c2 * x1 * x1 = c0 at hq1 hq3
  have he3 : 2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x1 + x3 + (u - (x1 + x1 + x3)))) := by grind
  generalize u - (x1 + x1 + x3) = w at he3
  have r : ∀ X, OnCurve (.aff X (c2 * X * X + c1 * X + c0)) → (X = x1 ∨ X = x3) →
      (c1 * c1 + 2 * c2 * c0 - c2 * c2 * (x1 * x1 + x1 * x3 + x1 * w + x1 * x3 + x1 * w + x3 * w)) * X * X
      + (2 * c1 * c0 - a + c2 * c2 * (x1 * x1 * x3 + x1 * x1 * w + x1 * x3 * w + x1 * x3 * w)) * X
      + (c0 * c0 - b - c2 * c2 * (x1 * x1 * x3 * w)) = 0 := by
    intro X hX hX'
    rw [quartic_eval a b x1 x1 x3 c2 c1 c0 w X he3]
    exact quartic_root a b x1 x1 x3 c2 c1 c0 w X hX (hX'.elim .inl (fun h => .inr (.inr h)))
  have hder := quartic_deriv a x1 x3 c2 c1 c0 w he3
  rw [← hq1, hl] at hder
  obtain ⟨r2, r1, _⟩ := quad_zero' _ _ _ x1 x3 h13 (r x1 (hq1 ▸ h1) (.inl rfl))
    (by rw [hder]; grind) (r x3 (hq3 ▸ h3) (.inr rfl))
  exact ⟨hq1, hq3, he3, eq_of_sub_eq_zero' r2, eq_neg_of_add_eq_zero' (by rw [← r1])⟩

/-! ## Associativity -/

omit [WeierstrassCurve K] [DecidableEq K] in
theorem e3_cyc {c2 c1 x1 x2 x3 w : K} (e : 2 * c2 * c1 - 1 = -(c2 * c2 * (x1 + x2 + x3 + w))) :
    2 * c2 * c1 - 1 = -(c2 * c2 * (x2 + x3 + x1 + w)) := by grind

omit [WeierstrassCurve K] [DecidableEq K] in
theorem e2_cyc {c2 c1 c0 x1 x2 x3 w : K}
    (e : c1 * c1 + 2 * c2 * c0 = c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w)) :
    c1 * c1 + 2 * c2 * c0 = c2 * c2 * (x2 * x3 + x2 * x1 + x2 * w + x3 * x1 + x3 * w + x1 * w) := by
  grind

omit [DecidableEq K] in
theorem e1_cyc {c2 c1 c0 x1 x2 x3 w : K}
    (e : 2 * c1 * c0 - a = -(c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w))) :
    2 * c1 * c0 - a = -(c2 * c2 * (x2 * x3 * x1 + x2 * x3 * w + x2 * x1 * w + x3 * x1 * w)) := by
  grind

omit [WeierstrassCurve K] [DecidableEq K] in
theorem eq_neg_comm {P Q : Point K} (h : P = neg Q) : Q = neg P := by
  subst h; simp

omit [WeierstrassCurve K] [DecidableEq K] in
theorem aff_ne_neg_of_x_ne {x1 y1 x2 y2 : K} (h : x1 ≠ x2) :
    Point.aff x2 y2 ≠ neg (.aff x1 y1) := by
  intro h'; simp only [neg, Point.aff.injEq] at h'; exact h h'.1.symm

/-- Associativity, so that the points form a group (SEC 1 §2.2.1). -/
theorem add_assoc {P1 P2 P3 : Point K} (h1 : OnCurve P1) (h2 : OnCurve P2) (h3 : OnCurve P3) :
    add (add P1 P2) P3 = add P1 (add P2 P3) := by
  by_cases c1 : P2 = neg P1
  · subst c1
    have := add_neg_cancel h3 (onCurve_neg h1)
    rw [neg_neg] at this
    rw [add_neg, zero_add, add_comm (neg P1) P3, add_comm P1, this]
  by_cases c2 : P3 = neg P2
  · subst c2
    rw [add_neg, add_zero, add_neg_cancel h1 h2]
  by_cases c3 : add P1 P2 = neg P3
  · have e : P3 = add (neg P1) (neg P2) := by rw [← neg_add, c3, neg_neg]
    have hT : add P2 P3 = neg P1 := by
      have := add_neg_cancel (onCurve_neg h1) (onCurve_neg h2)
      rw [neg_neg] at this
      rw [e, add_comm]; exact this
    rw [c3, hT, add_comm (neg P3), add_neg, add_neg]
  by_cases c4 : add P2 P3 = neg P1
  · have e : P1 = add (neg P2) (neg P3) := by rw [← neg_add, c4, neg_neg]
    have hS : add P1 P2 = neg P3 := by
      have := add_neg_cancel (onCurve_neg h3) (onCurve_neg h2)
      rw [neg_neg] at this
      rw [e, add_comm (neg P2)]; exact this
    exact absurd hS c3
  cases P1 with
  | zero => simp
  | aff x1 y1 =>
  cases P2 with
  | zero => simp
  | aff x2 y2 =>
  cases P3 with
  | zero => simp
  | aff x3 y3 =>
  by_cases x13 : x1 = x3
  · subst x13
    rcases y_eq_or_eq_neg h1 h3 with hy | hy
    · subst hy
      rw [add_comm (add _ _), add_comm (Point.aff x2 y2)]
    · have e : Point.aff x1 y3 = neg (.aff x1 y1) := by
        simp only [neg, Point.aff.injEq, true_and]; grind
      have lhs : add (add (.aff x1 y1) (.aff x2 y2)) (neg (.aff x1 y1)) = .aff x2 y2 := by
        rw [add_comm (Point.aff x1 y1)]; exact add_neg_cancel h2 h1
      have rhs : add (.aff x1 y1) (add (.aff x2 y2) (neg (.aff x1 y1))) = .aff x2 y2 := by
        rw [add_comm (Point.aff x1 y1)]
        have := add_neg_cancel h2 (onCurve_neg h1)
        rwa [neg_neg] at this
      rw [e, lhs, rhs]
  by_cases x12 : x1 = x2
  · subst x12
    have hy : y1 = y2 := by
      rcases y_eq_or_eq_neg h1 h2 with hy | hy
      · exact hy
      · exfalso; apply c1; simp only [neg, Point.aff.injEq, true_and]; grind
    subst hy
    have hy0 : y1 ≠ 0 := by
      intro h0; apply c1; subst h0; simp only [neg]; rw [neg_zero']
    obtain ⟨c2, c1', c0, w, hq1, hq3, e3, e2, e1⟩ := parabola_of_tangent h1 h3 hy0 x13 c3
    rw [add_add_of_parabola hq1 hq1 hq3 e3 e2 e1 c1 c3, add_comm (Point.aff x1 y1) (add _ _),
      add_add_of_parabola hq1 hq3 hq1 (e3_cyc e3) (e2_cyc e2) (e1_cyc e1)
        (aff_ne_neg_of_x_ne x13) c4]
  by_cases x23 : x2 = x3
  · subst x23
    have hy : y2 = y3 := by
      rcases y_eq_or_eq_neg h2 h3 with hy | hy
      · exact hy
      · exfalso; apply c2; simp only [neg, Point.aff.injEq, true_and]; grind
    subst hy
    have hy0 : y2 ≠ 0 := by
      intro h0; apply c2; subst h0; simp only [neg]; rw [neg_zero']
    obtain ⟨c2', c1', c0, w, hq2, hq1, e3, e2, e1⟩ :=
      parabola_of_tangent h2 h1 hy0 (Ne.symm x12) c4
    rw [add_comm (Point.aff x1 y1) (add _ _),
      add_add_of_parabola hq2 hq2 hq1 e3 e2 e1 c2 c4, add_comm (Point.aff x1 y1),
      add_add_of_parabola hq2 hq1 hq2 (e3_cyc e3) (e2_cyc e2) (e1_cyc e1)
        (fun h => c1 (eq_neg_comm h)) (by rw [add_comm]; exact c3)]
  obtain ⟨c2', c1', c0, w, hq1, hq2, hq3, e3, e2, e1⟩ :=
    parabola_of_three h1 h2 h3 x12 x13 x23 c3
  rw [add_add_of_parabola hq1 hq2 hq3 e3 e2 e1 c1 c3, add_comm (Point.aff x1 y1),
    add_add_of_parabola hq2 hq3 hq1 (e3_cyc e3) (e2_cyc e2) (e1_cyc e1) c2 c4]

/-! ## Scalar multiplication -/

theorem add_self_eq_dbl (P : Point K) : add P P = dbl P := by
  cases P with
  | zero => rfl
  | aff x y => exact add_self x y

/-- `[n]P`: `[0]P = O`, `[n+1]P = [n]P + P`. -/
def smul : Nat → Point K → Point K
  | 0, _ => .zero
  | n + 1, P => add (smul n P) P

@[simp] theorem smul_zero_left (P : Point K) : smul 0 P = .zero := rfl

theorem smul_succ (n : Nat) (P : Point K) : smul (n + 1) P = add (smul n P) P := rfl

@[simp] theorem smul_one (P : Point K) : smul 1 P = P := by simp [smul]

theorem smul_two (P : Point K) : smul 2 P = dbl P := by
  rw [smul_succ, smul_one, add_self_eq_dbl]

theorem onCurve_smul (n : Nat) {P : Point K} (h : OnCurve P) : OnCurve (smul n P) := by
  induction n with
  | zero => trivial
  | succ n ih => exact onCurve_add ih h

theorem smul_add (m n : Nat) {P : Point K} (h : OnCurve P) :
    smul (m + n) P = add (smul m P) (smul n P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, smul_succ, ih, smul_succ,
      add_assoc (onCurve_smul m h) (onCurve_smul n h) h]

theorem smul_mul (m n : Nat) {P : Point K} (h : OnCurve P) :
    smul (m * n) P = smul m (smul n P) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, smul_add _ _ h, ih, smul_succ]

theorem smul_comm (m n : Nat) {P : Point K} (h : OnCurve P) :
    smul m (smul n P) = smul n (smul m P) := by
  rw [← smul_mul _ _ h, ← smul_mul _ _ h, Nat.mul_comm]

@[simp] theorem smul_zero (n : Nat) : smul n (.zero : Point K) = .zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [smul_succ, ih]; rfl

theorem smul_neg (n : Nat) (P : Point K) : smul n (neg P) = neg (smul n P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [smul_succ, smul_succ, ih, neg_add]

/-- If `[l]P = O`, scalars act modulo `l`. -/
theorem smul_mod_of_smul_eq_zero {l : Nat} {P : Point K} (hP : OnCurve P)
    (h : smul l P = .zero) (n : Nat) : smul n P = smul (n % l) P := by
  conv => lhs; rw [← Nat.div_add_mod n l]
  rw [smul_add _ _ hP, Nat.mul_comm, smul_mul _ _ hP, h, smul_zero, zero_add]

theorem smul_congr_mod {l : Nat} {P : Point K} (hP : OnCurve P) (h : smul l P = .zero)
    {m n : Nat} (hmn : m % l = n % l) : smul m P = smul n P := by
  rw [smul_mod_of_smul_eq_zero hP h m, smul_mod_of_smul_eq_zero hP h n, hmn]

end Weierstrass

end Spec.EcGroup
