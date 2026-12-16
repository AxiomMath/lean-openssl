module

@[expose] public section

/-!
# The group law of an ordinary binary curve, from scratch

The curve is `y² + xy = x³ + ax² + b` over a field of characteristic `2` with `b ≠ 0` (SEC 1
§2.2.2). `add` makes its tests in the same order as spec/curves/binary's `add`. Associativity uses the
parabola `y = q(x)` through `P1, P2, P3`, as `EcGroupWeierstrass` does: here
`q² + xq + x³ + ax² + b` has leading coefficient `c2²` and `x³`-coefficient `c2 + 1`, and
`(P1 + P2) + P3 = −(w, q(w))` for its fourth root `w`.
-/

set_option autoImplicit false

namespace Spec.EcGroup

open Lean.Grind

/-- An ordinary binary curve `y² + xy = x³ + ax² + b` over a field `K` of characteristic `2`,
nonsingular as `b ≠ 0`. -/
class CharTwoCurve (K : Type) [Field K] [IsCharP K 2] where
  a : K
  b : K
  b_ne_zero : b ≠ 0

namespace Binary

/-- A point: `O` or an affine pair, on the curve or not (`OnCurve`), as in spec/curves/binary. -/
inductive Point (K : Type) where
  /-- `O`, the point at infinity. -/
  | zero
  /-- An affine point `(x, y)`. -/
  | aff (x y : K)
  deriving DecidableEq

variable {K : Type} [Field K] [IsCharP K 2]

/-! ## Field helpers -/

theorem eq_of_add_eq_zero {x y : K} (h : x + y = 0) : x = y := by grind

theorem add_ne_zero_of_ne {x y : K} (h : x ≠ y) : x + y ≠ 0 := fun h' => h (eq_of_add_eq_zero h')

theorem div_eq_of_mul_eq {n c l : K} (hc : c ≠ 0) (h : l * c = n) : n / c = l := by
  have := Field.div_mul_cancel (x := n) hc
  grind

theorem mul_ne_zero' {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h; rcases Field.of_mul_eq_zero h with h | h <;> contradiction

/-- Squaring is injective in characteristic `2`. -/
theorem eq_of_sq_eq {x y : K} (h : x * x = y * y) : x = y := by
  have : (x + y) * (x + y) = 0 := by grind
  rcases Field.of_mul_eq_zero this with h | h <;> exact eq_of_add_eq_zero h

/-- `x + y/x = λ` from `(λ + x) x = y`. -/
theorem tangent_slope {x y l : K} (hx : x ≠ 0) (h : l * x = x * x + y) : x + y / x = l := by
  have := div_eq_of_mul_eq hx (show (l + x) * x = y by grind)
  grind

/-! ## The polynomial identities

Each takes its quantities as variables, with their definitions as hypotheses, so that `grind`
sees a small problem. -/

section identities

variable (a b : K)

/-- The line `y = λx + ν` through `(x1, y1)` and `(x2, y2)` meets the curve where
`(X + x1)(X + x2)(X + x3)` vanishes, `x3 = λ² + λ + x1 + x2 + a`. -/
theorem cubic_chord (x1 y1 x2 y2 l X : K)
    (h1 : y1 * y1 + x1 * y1 = x1 * x1 * x1 + a * x1 * x1 + b)
    (h2 : y2 * y2 + x2 * y2 = x2 * x2 * x2 + a * x2 * x2 + b)
    (hx : x1 ≠ x2) (hl : l * (x1 + x2) = y1 + y2) :
    (l * X + (y1 + l * x1)) * (l * X + (y1 + l * x1)) + X * (l * X + (y1 + l * x1))
      + X * X * X + a * X * X + b
      = (X + x1) * (X + x2) * (X + (l * l + l + x1 + x2 + a)) := by
  have hd := add_ne_zero_of_ne hx
  grind

/-- The tangent `y = λx + ν` at `(x1, y1)` meets the curve where `(X + x1)²(X + x3)` vanishes,
`x3 = λ² + λ + a`. -/
theorem cubic_tangent (x1 y1 l X : K)
    (h1 : y1 * y1 + x1 * y1 = x1 * x1 * x1 + a * x1 * x1 + b) (hl : l * x1 = x1 * x1 + y1) :
    (l * X + (y1 + l * x1)) * (l * X + (y1 + l * x1)) + X * (l * X + (y1 + l * x1))
      + X * X * X + a * X * X + b
      = (X + x1) * (X + x1) * (X + (l * l + l + x1 + x1 + a)) := by
  grind

/-- The third point of a chord is on the curve. -/
theorem onCurve_chord (x1 y1 x2 y2 l : K)
    (h1 : y1 * y1 + x1 * y1 = x1 * x1 * x1 + a * x1 * x1 + b)
    (h2 : y2 * y2 + x2 * y2 = x2 * x2 * x2 + a * x2 * x2 + b)
    (hx : x1 ≠ x2) (hl : l * (x1 + x2) = y1 + y2) :
    (l * (x1 + (l * l + l + x1 + x2 + a)) + (l * l + l + x1 + x2 + a) + y1)
      * (l * (x1 + (l * l + l + x1 + x2 + a)) + (l * l + l + x1 + x2 + a) + y1)
      + (l * l + l + x1 + x2 + a)
      * (l * (x1 + (l * l + l + x1 + x2 + a)) + (l * l + l + x1 + x2 + a) + y1)
    = (l * l + l + x1 + x2 + a) * (l * l + l + x1 + x2 + a) * (l * l + l + x1 + x2 + a)
      + a * (l * l + l + x1 + x2 + a) * (l * l + l + x1 + x2 + a) + b := by
  have hd := add_ne_zero_of_ne hx
  grind

/-- The third point of a tangent is on the curve. -/
theorem onCurve_tangent (x1 y1 l : K)
    (h1 : y1 * y1 + x1 * y1 = x1 * x1 * x1 + a * x1 * x1 + b) (hl : l * x1 = x1 * x1 + y1) :
    (l * (x1 + (l * l + l + x1 + x1 + a)) + (l * l + l + x1 + x1 + a) + y1)
      * (l * (x1 + (l * l + l + x1 + x1 + a)) + (l * l + l + x1 + x1 + a) + y1)
      + (l * l + l + x1 + x1 + a)
      * (l * (x1 + (l * l + l + x1 + x1 + a)) + (l * l + l + x1 + x1 + a) + y1)
    = (l * l + l + x1 + x1 + a) * (l * l + l + x1 + x1 + a) * (l * l + l + x1 + x1 + a)
      + a * (l * l + l + x1 + x1 + a) * (l * l + l + x1 + x1 + a) + b := by
  grind

/-- A chord whose third point is `x2` is the tangent at `(x2, y2)`. -/
theorem tangent_of_chord (x1 y1 x2 y2 l : K)
    (h1 : y1 * y1 + x1 * y1 = x1 * x1 * x1 + a * x1 * x1 + b)
    (h2 : y2 * y2 + x2 * y2 = x2 * x2 * x2 + a * x2 * x2 + b)
    (hx : x1 ≠ x2) (hl : l * (x1 + x2) = y1 + y2) (h3 : l * l + l + x1 + x2 + a = x2) :
    l * x2 = x2 * x2 + y2 := by
  have hd := add_ne_zero_of_ne hx
  grind

/-- `q² + Xq + X³ + aX² + b − c2² (X + x1)(X + x2)(X + x3)(X + w)` is the quadratic
`r2 X² + r1 X + r0`, once the `X³` coefficients agree (`e3`). -/
theorem quartic_eval (x1 x2 x3 c2 c1 c0 w X : K)
    (e3 : c2 + 1 = c2 * c2 * (x1 + x2 + x3 + w)) :
    (c2 * X * X + c1 * X + c0) * (c2 * X * X + c1 * X + c0) + X * (c2 * X * X + c1 * X + c0)
      + X * X * X + a * X * X + b + c2 * c2 * ((X + x1) * (X + x2) * (X + x3) * (X + w))
    = (c1 * c1 + c1 + a + c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w)) * X * X
      + (c0 + c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w)) * X
      + (c0 * c0 + b + c2 * c2 * (x1 * x2 * x3 * w)) := by
  grind

/-- ... which vanishes at a root of `q² + Xq + X³ + aX² + b` among `x1, x2, x3`. -/
theorem quartic_root (x1 x2 x3 c2 c1 c0 w X : K)
    (hX : (c2 * X * X + c1 * X + c0) * (c2 * X * X + c1 * X + c0) + X * (c2 * X * X + c1 * X + c0)
      = X * X * X + a * X * X + b)
    (h : X = x1 ∨ X = x2 ∨ X = x3) :
    (c2 * X * X + c1 * X + c0) * (c2 * X * X + c1 * X + c0) + X * (c2 * X * X + c1 * X + c0)
      + X * X * X + a * X * X + b + c2 * c2 * ((X + x1) * (X + x2) * (X + x3) * (X + w)) = 0 := by
  rcases h with rfl | rfl | rfl <;> grind

/-- At a double root `x1` of the tangent parabola, the `X` coefficient of `quartic_eval`
vanishes. -/
theorem tangent_coeff (x1 y1 x3 c2 c1 c0 w : K) (hq1 : y1 = c2 * x1 * x1 + c1 * x1 + c0)
    (e3 : c2 + 1 = c2 * c2 * (x1 + x1 + x3 + w)) (hl : c1 * x1 = x1 * x1 + y1) :
    c0 + c2 * c2 * (x1 * x1 * x3 + x1 * x1 * w + x1 * x3 * w + x1 * x3 * w) = 0 := by
  grind

end identities

/-- A quadratic with three distinct roots is zero. -/
theorem quad_zero (r2 r1 r0 x1 x2 x3 : K) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (e1 : r2 * x1 * x1 + r1 * x1 + r0 = 0) (e2 : r2 * x2 * x2 + r1 * x2 + r0 = 0)
    (e3 : r2 * x3 * x3 + r1 * x3 + r0 = 0) : r2 = 0 ∧ r1 = 0 ∧ r0 = 0 := by
  have d12 := add_ne_zero_of_ne h12
  have d13 := add_ne_zero_of_ne h13
  have d23 := add_ne_zero_of_ne h23
  have hr2 : r2 = 0 := by grind
  refine ⟨hr2, ?_, ?_⟩ <;> grind

/-- A quadratic `r2 X² + r0` with two distinct roots is zero. -/
theorem quad_zero' (r2 r1 r0 x1 x3 : K) (h13 : x1 ≠ x3) (hr1 : r1 = 0)
    (e1 : r2 * x1 * x1 + r1 * x1 + r0 = 0) (e3 : r2 * x3 * x3 + r1 * x3 + r0 = 0) :
    r2 = 0 ∧ r0 = 0 := by
  subst hr1
  have d13 := add_ne_zero_of_ne h13
  have hr2 : r2 = 0 := by
    have : r2 * ((x1 + x3) * (x1 + x3)) = 0 := by grind
    rcases Field.of_mul_eq_zero this with h | h
    · exact h
    · exact absurd h (mul_ne_zero' d13 d13)
  exact ⟨hr2, by grind⟩

/-! ### The parabola identities

`l1` is the slope of the line through `P1` and `P2`, and `L` that of the line through `P1 + P2`
and `P3`. -/

section parabola

variable (a : K)

/-- `P1 + P2 = (x4, y4)` lies on the line of slope `L` through `P3`. -/
theorem parabola_on_line (x1 y1 x2 x3 y3 c2 c1 c0 w l1 x4 y4 L : K)
    (hy1 : y1 = c2 * x1 * x1 + c1 * x1 + c0) (hy3 : y3 = c2 * x3 * x3 + c1 * x3 + c0)
    (e3 : c2 + 1 = c2 * c2 * (x1 + x2 + x3 + w))
    (e2 : c1 * c1 + c1 + a = c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w))
    (hl1 : l1 = c1 + c2 * (x1 + x2)) (hx4 : x4 = l1 * l1 + l1 + x1 + x2 + a)
    (hy4 : y4 = l1 * (x1 + x4) + x4 + y1) (hL : L = c1 + c2 * (x3 + w)) :
    y4 = L * (x4 + x3) + y3 := by
  subst hy1 hy3 hl1 hx4 hy4 hL
  grind

/-- The third point of the line of slope `L` through `P1 + P2` and `P3` has `x = w`. -/
theorem parabola_x (x1 x2 x3 c2 c1 w l1 x4 L : K)
    (e3 : c2 + 1 = c2 * c2 * (x1 + x2 + x3 + w))
    (e2 : c1 * c1 + c1 + a = c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w))
    (hl1 : l1 = c1 + c2 * (x1 + x2)) (hx4 : x4 = l1 * l1 + l1 + x1 + x2 + a)
    (hL : L = c1 + c2 * (x3 + w)) :
    L * L + L + x4 + x3 + a = w := by
  subst hl1 hx4 hL
  grind

/-- ... and `y = w + q(w)`. -/
theorem parabola_y (x3 y3 c2 c1 c0 w x4 y4 L : K)
    (hy3 : y3 = c2 * x3 * x3 + c1 * x3 + c0) (hL : L = c1 + c2 * (x3 + w))
    (h : y4 = L * (x4 + x3) + y3) (hX : L * L + L + x4 + x3 + a = w) :
    L * (x4 + w) + w + y4 = w + (c2 * w * w + c1 * w + c0) := by
  subst hy3 hL h
  grind

/-- When `P1 + P2 = P3`, the line of slope `L` is the tangent at `P3`. -/
theorem parabola_tangent3 (x1 x2 x3 y3 c2 c1 c0 w l1 x4 L : K)
    (hy3 : y3 = c2 * x3 * x3 + c1 * x3 + c0)
    (e3 : c2 + 1 = c2 * c2 * (x1 + x2 + x3 + w))
    (e2 : c1 * c1 + c1 + a = c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w))
    (e1 : c0 = c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w))
    (hl1 : l1 = c1 + c2 * (x1 + x2)) (hx4 : x4 = l1 * l1 + l1 + x1 + x2 + a)
    (hL : L = c1 + c2 * (x3 + w)) (h : x4 = x3) :
    L * x3 = x3 * x3 + y3 := by
  subst hy3 hl1 hL
  subst hx4
  grind

/-- When `P1 = P2`, the line of slope `l1` is the tangent at `P1`. -/
theorem parabola_tangent1 (x1 y1 x3 c2 c1 c0 w : K)
    (hy1 : y1 = c2 * x1 * x1 + c1 * x1 + c0)
    (e3 : c2 + 1 = c2 * c2 * (x1 + x1 + x3 + w))
    (e2 : c1 * c1 + c1 + a = c2 * c2 * (x1 * x1 + x1 * x3 + x1 * w + x1 * x3 + x1 * w + x3 * w))
    (e1 : c0 = c2 * c2 * (x1 * x1 * x3 + x1 * x1 * w + x1 * x3 * w + x1 * x3 * w)) :
    (c1 + c2 * (x1 + x1)) * x1 = x1 * x1 + y1 := by
  subst hy1
  grind

end parabola

/-! ## Points and the group law -/

/-- `−P = (x, x + y)`. -/
def neg : Point K → Point K
  | .zero => .zero
  | .aff x y => .aff x (x + y)

@[simp] theorem neg_zero : neg (.zero : Point K) = .zero := rfl

@[simp] theorem neg_neg (P : Point K) : neg (neg P) = P := by
  cases P with
  | zero => rfl
  | aff x y => simp only [neg, Point.aff.injEq]; constructor <;> grind

/-- A point with `x = 0` is its own negative. -/
theorem neg_aff_zero (y : K) : neg (.aff 0 y) = .aff 0 y := by
  simp only [neg, Point.aff.injEq]; constructor <;> grind

variable [CharTwoCurve K]

open CharTwoCurve (a b)

/-- The curve equation `y² + xy = x³ + ax² + b`; `O` is on the curve. -/
def OnCurve : Point K → Prop
  | .zero => True
  | .aff x y => y * y + x * y = x * x * x + a * x * x + b

/-- The sum of `(x1, y1)` and a point with abscissa `x2` along a line of slope `λ`: SEC 1 §2.2.2's
`x3 = λ² + λ + x1 + x2 + a` and `y3 = λ(x1 + x3) + x3 + y1`. -/
def lineAdd (l x1 y1 x2 : K) : Point K :=
  .aff (l * l + l + x1 + x2 + a) (l * (x1 + (l * l + l + x1 + x2 + a)) + (l * l + l + x1 + x2 + a) + y1)

theorem lineAdd_neg (l x1 y1 x2 : K) :
    lineAdd (l + 1) x1 (x1 + y1) x2 = neg (lineAdd l x1 y1 x2) := by
  simp only [lineAdd, neg, Point.aff.injEq]
  constructor <;> grind

theorem onCurve_neg {P : Point K} (h : OnCurve P) : OnCurve (neg P) := by
  cases P with
  | zero => trivial
  | aff x y => simp only [OnCurve, neg] at h ⊢; grind

/-- Two points of the curve with the same abscissa are equal or opposite. -/
theorem y_eq_or_eq_neg {x y1 y2 : K} (h1 : OnCurve (.aff x y1)) (h2 : OnCurve (.aff x y2)) :
    y1 = y2 ∨ y1 = x + y2 := by
  simp only [OnCurve] at h1 h2
  have : (y1 + y2) * (y1 + y2 + x) = 0 := by grind
  rcases Field.of_mul_eq_zero this with h | h
  · left; exact eq_of_add_eq_zero h
  · right; grind

/-- On the curve, `x = 0` has one point. -/
theorem y_eq_of_x_zero {y1 y2 : K} (h1 : OnCurve (.aff 0 y1)) (h2 : OnCurve (.aff 0 y2)) :
    y1 = y2 := by
  rcases y_eq_or_eq_neg h1 h2 with h | h
  · exact h
  · grind

/-- `(0, 0)` is not on the curve, as `b ≠ 0`. -/
theorem not_onCurve_zero_zero : ¬ OnCurve (.aff (0 : K) 0) := by
  intro h; apply CharTwoCurve.b_ne_zero (K := K); simp only [OnCurve] at h; grind

theorem onCurve_lineAdd_chord {x1 y1 x2 y2 l : K} (h1 : OnCurve (.aff x1 y1))
    (h2 : OnCurve (.aff x2 y2)) (hx : x1 ≠ x2) (hl : l * (x1 + x2) = y1 + y2) :
    OnCurve (lineAdd l x1 y1 x2) :=
  onCurve_chord a b x1 y1 x2 y2 l h1 h2 hx hl

theorem onCurve_lineAdd_tangent {x1 y1 l : K} (h1 : OnCurve (.aff x1 y1))
    (hl : l * x1 = x1 * x1 + y1) : OnCurve (lineAdd l x1 y1 x1) :=
  onCurve_tangent a b x1 y1 l h1 hl

variable [DecidableEq K]

/-- SEC 1 §2.2.2's rules, as spec/curves/binary's `add` writes them: `O` for `x1 = x2` with `y1 ≠ y2`
or `x1 = 0`; else the tangent `λ = x1 + y1/x1` for `x1 = x2`, the chord
`λ = (y1 + y2)/(x1 + x2)` for `x1 ≠ x2`. -/
def add : Point K → Point K → Point K
  | .zero, q => q
  | .aff x y, .zero => .aff x y
  | .aff x1 y1, .aff x2 y2 =>
    if x1 = x2 ∧ (y1 ≠ y2 ∨ x1 = 0) then .zero
    else lineAdd (if x1 = x2 then x1 + y1 / x1 else (y1 + y2) / (x1 + x2)) x1 y1 x2

@[simp] theorem zero_add (P : Point K) : add .zero P = P := by cases P <;> rfl

@[simp] theorem add_zero (P : Point K) : add P .zero = P := by cases P <;> rfl

theorem add_of_ne {x1 y1 x2 y2 : K} (h : x1 ≠ x2) :
    add (.aff x1 y1) (.aff x2 y2) = lineAdd ((y1 + y2) / (x1 + x2)) x1 y1 x2 := by
  simp [add, h]

theorem add_chord {x1 y1 x2 y2 l : K} (h : x1 ≠ x2) (hl : l * (x1 + x2) = y1 + y2) :
    add (.aff x1 y1) (.aff x2 y2) = lineAdd l x1 y1 x2 := by
  rw [add_of_ne h, div_eq_of_mul_eq (add_ne_zero_of_ne h) hl]

theorem add_self_of_ne {x y : K} (hx : x ≠ 0) :
    add (.aff x y) (.aff x y) = lineAdd (x + y / x) x y x := by
  simp [add, hx]

theorem add_tangent {x y l : K} (hx : x ≠ 0) (hl : l * x = x * x + y) :
    add (.aff x y) (.aff x y) = lineAdd l x y x := by
  rw [add_self_of_ne hx, tangent_slope hx hl]

theorem add_self_zero (y : K) : add (.aff 0 y) (.aff 0 y) = .zero := by
  simp [add]

theorem add_of_ne_y {x y1 y2 : K} (h : y1 ≠ y2) : add (.aff x y1) (.aff x y2) = .zero := by
  simp [add, h]

@[simp] theorem add_neg (P : Point K) : add P (neg P) = .zero := by
  cases P with
  | zero => rfl
  | aff x y =>
    by_cases hx : x = 0
    · subst hx; rw [neg_aff_zero, add_self_zero]
    · exact add_of_ne_y (by intro h; apply hx; grind)

theorem neg_add (P Q : Point K) : neg (add P Q) = add (neg P) (neg Q) := by
  cases P with
  | zero => simp
  | aff x1 y1 =>
    cases Q with
    | zero => rfl
    | aff x2 y2 =>
      show neg (add (.aff x1 y1) (.aff x2 y2)) = add (.aff x1 (x1 + y1)) (.aff x2 (x2 + y2))
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = y2
        · subst hy
          by_cases hx0 : x1 = 0
          · subst hx0; rw [add_self_zero, add_self_zero]; rfl
          · rw [add_tangent hx0 (l := x1 + y1 / x1) (by
                have := Field.div_mul_cancel (x := y1) hx0; grind),
              add_tangent hx0 (l := x1 + y1 / x1 + 1) (by
                have := Field.div_mul_cancel (x := y1) hx0; grind), lineAdd_neg]
        · have : x1 + y1 ≠ x1 + y2 := by intro h; apply hy; grind
          rw [add_of_ne_y hy, add_of_ne_y this]; rfl
      · have hd := add_ne_zero_of_ne hx
        have hl := Field.div_mul_cancel (x := y1 + y2) hd
        rw [add_chord hx hl, add_chord hx (l := (y1 + y2) / (x1 + x2) + 1) (by grind),
          lineAdd_neg]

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
        · rw [add_of_ne_y hy, add_of_ne_y (Ne.symm hy)]
      · have hd := add_ne_zero_of_ne hx
        have hl := Field.div_mul_cancel (x := y1 + y2) hd
        rw [add_chord hx hl, add_chord (Ne.symm hx) (l := (y1 + y2) / (x1 + x2)) (by grind)]
        simp only [lineAdd, Point.aff.injEq]
        constructor <;> grind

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
        · subst hy
          by_cases hx0 : x1 = 0
          · subst hx0; rw [add_self_zero]; trivial
          · have hl : (x1 + y1 / x1) * x1 = x1 * x1 + y1 := by
              have := Field.div_mul_cancel (x := y1) hx0; grind
            rw [add_tangent hx0 hl]
            exact onCurve_lineAdd_tangent hP hl
        · rw [add_of_ne_y hy]; trivial
      · have hl := Field.div_mul_cancel (x := y1 + y2) (add_ne_zero_of_ne hx)
        rw [add_chord hx hl]
        exact onCurve_lineAdd_chord hP hQ hx hl

/-- Doubling: `x(2P) = x² + b/x²` for `x ≠ 0` (SEC 1 §2.2.2 rule 5). -/
theorem add_self_x {x y : K} (h : OnCurve (.aff x y)) (hx : x ≠ 0) :
    ∃ y', add (.aff x y) (.aff x y) = .aff (x * x + b / (x * x)) y' := by
  have hl : (x + y / x) * x = x * x + y := by
    have := Field.div_mul_cancel (x := y) hx; grind
  rw [add_tangent hx hl]
  have hxx := mul_ne_zero' hx hx
  have hd := Field.div_mul_cancel (x := b) hxx
  have hxeq : (x + y / x) * (x + y / x) + (x + y / x) + x + x + a = x * x + b / (x * x) := by
    simp only [OnCurve] at h
    generalize x + y / x = l at hl
    generalize b / (x * x) = d at hd
    apply eq_of_add_eq_zero
    have : (l * l + l + x + x + a + (x * x + d)) * (x * x) = 0 := by grind
    rcases Field.of_mul_eq_zero this with h | h
    · exact h
    · exact absurd h hxx
  exact ⟨_, by unfold lineAdd; rw [hxeq]⟩

/-! ## Cancellation: `(P + Q) + (−Q) = P` -/

/-- The sum along a chord or tangent through `P` and `Q`, plus `−Q`, is `P`: its line to `−Q`
has slope `λ + 1`. -/
theorem lineAdd_add_neg {x1 y1 x2 y2 l : K} (h1 : OnCurve (.aff x1 y1))
    (h2 : OnCurve (.aff x2 y2))
    (hl : (x1 ≠ x2 ∧ l * (x1 + x2) = y1 + y2) ∨ (x1 = x2 ∧ y1 = y2 ∧ l * x1 = x1 * x1 + y1)) :
    add (lineAdd l x1 y1 x2) (.aff x2 (x2 + y2)) = .aff x1 y1 := by
  have hl' : l * (x1 + x2) = y1 + y2 := by
    rcases hl with ⟨_, h⟩ | ⟨h, h', _⟩
    · exact h
    · subst h h'; grind
  unfold lineAdd
  generalize hx4 : l * l + l + x1 + x2 + a = x4
  generalize hy4 : l * (x1 + x4) + x4 + y1 = y4
  by_cases h4 : x4 = x2
  · subst h4
    have hy : y4 = x4 + y2 := by grind
    have ht : l * x4 = x4 * x4 + y2 := by
      rcases hl with ⟨hx, h⟩ | ⟨h, h', h''⟩
      · exact tangent_of_chord a b x1 y1 x4 y2 l h1 h2 hx h hx4
      · subst h h'; exact h''
    have hx0 : x4 ≠ 0 := by
      intro h0; subst h0
      exact not_onCurve_zero_zero (show y2 = 0 by grind ▸ h2)
    rw [hy, add_tangent hx0 (l := l + 1) (by grind)]
    simp only [lineAdd, Point.aff.injEq]
    constructor <;> grind
  · rw [add_chord h4 (l := l + 1) (by grind)]
    simp only [lineAdd, Point.aff.injEq]
    constructor <;> grind

/-- SEC 1 §2.2.2's rules undo each other. -/
theorem add_neg_cancel {P Q : Point K} (hP : OnCurve P) (hQ : OnCurve Q) :
    add (add P Q) (neg Q) = P := by
  cases P with
  | zero => simp
  | aff x1 y1 =>
    cases Q with
    | zero => rfl
    | aff x2 y2 =>
      show add (add (.aff x1 y1) (.aff x2 y2)) (.aff x2 (x2 + y2)) = .aff x1 y1
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = y2
        · subst hy
          by_cases hx0 : x1 = 0
          · subst hx0; rw [add_self_zero, zero_add]; simp only [Point.aff.injEq]; grind
          · have hl : (x1 + y1 / x1) * x1 = x1 * x1 + y1 := by
              have := Field.div_mul_cancel (x := y1) hx0; grind
            rw [add_tangent hx0 hl]
            exact lineAdd_add_neg hP hQ (.inr ⟨rfl, rfl, hl⟩)
        · have : y1 = x1 + y2 := (y_eq_or_eq_neg hP hQ).resolve_left hy
          rw [add_of_ne_y hy, zero_add, this]
      · have hl := Field.div_mul_cancel (x := y1 + y2) (add_ne_zero_of_ne hx)
        rw [add_chord hx hl]
        exact lineAdd_add_neg hP hQ (.inl ⟨hx, hl⟩)

/-- Cancellation: `P + R = Q + R` implies `P = Q`. -/
theorem add_right_cancel {P Q R : Point K} (hP : OnCurve P) (hQ : OnCurve Q) (hR : OnCurve R)
    (h : add P R = add Q R) : P = Q := by
  rw [← add_neg_cancel hP hR, h, add_neg_cancel hQ hR]

/-! ## The parabola through three points -/

/-- The core of associativity: if `q` passes through `P1, P2, P3` and `w` is the fourth root of
`q² + xq + x³ + ax² + b`, then `(P1 + P2) + P3 = (w, w + q(w))`. -/
theorem add_add_of_parabola {x1 y1 x2 y2 x3 y3 c2 c1 c0 w : K}
    (hy1 : y1 = c2 * x1 * x1 + c1 * x1 + c0) (hy2 : y2 = c2 * x2 * x2 + c1 * x2 + c0)
    (hy3 : y3 = c2 * x3 * x3 + c1 * x3 + c0)
    (e3 : c2 + 1 = c2 * c2 * (x1 + x2 + x3 + w))
    (e2 : c1 * c1 + c1 + a = c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w))
    (e1 : c0 = c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w))
    (h12 : Point.aff x2 y2 ≠ neg (.aff x1 y1))
    (h3 : add (.aff x1 y1) (.aff x2 y2) ≠ neg (.aff x3 y3)) :
    add (add (.aff x1 y1) (.aff x2 y2)) (.aff x3 y3) = .aff w (w + (c2 * w * w + c1 * w + c0)) := by
  have hS : add (.aff x1 y1) (.aff x2 y2) = lineAdd (c1 + c2 * (x1 + x2)) x1 y1 x2 := by
    by_cases hx : x1 = x2
    · subst hx
      have hy : y1 = y2 := by rw [hy1, hy2]
      subst hy
      have hx0 : x1 ≠ 0 := by
        intro h0; apply h12; subst h0; rw [neg_aff_zero]
      exact add_tangent hx0 (parabola_tangent1 a x1 y1 x3 c2 c1 c0 w hy1 e3 e2 e1)
    · exact add_chord hx (by rw [hy1, hy2]; grind)
  rw [hS] at h3 ⊢
  generalize hl1 : c1 + c2 * (x1 + x2) = l1 at h3 ⊢
  unfold lineAdd at h3 ⊢
  generalize hx4 : l1 * l1 + l1 + x1 + x2 + a = x4 at h3 ⊢
  generalize hy4 : l1 * (x1 + x4) + x4 + y1 = y4 at h3 ⊢
  have C1 := parabola_on_line a x1 y1 x2 x3 y3 c2 c1 c0 w l1 x4 y4 (c1 + c2 * (x3 + w))
    hy1 hy3 e3 e2 hl1.symm hx4.symm hy4.symm rfl
  have hT := parabola_tangent3 a x1 x2 x3 y3 c2 c1 c0 w l1 x4 (c1 + c2 * (x3 + w))
    hy3 e3 e2 e1 hl1.symm hx4.symm rfl
  have hX := parabola_x a x1 x2 x3 c2 c1 w l1 x4 (c1 + c2 * (x3 + w)) e3 e2 hl1.symm hx4.symm rfl
  have hY := parabola_y a x3 y3 c2 c1 c0 w x4 y4 (c1 + c2 * (x3 + w)) hy3 rfl C1 hX
  generalize hL : c1 + c2 * (x3 + w) = L at C1 hT hX hY
  have hfin : lineAdd L x4 y4 x3 = .aff w (w + (c2 * w * w + c1 * w + c0)) := by
    simp only [lineAdd, Point.aff.injEq]; rw [hX]; exact ⟨rfl, hY⟩
  by_cases hx : x4 = x3
  · have hy : y4 = y3 := by rw [C1, hx]; grind
    have hT' := hT hx
    subst hx hy
    have hx0 : x4 ≠ 0 := by
      intro h0; apply h3; subst h0; rw [neg_aff_zero]
    rw [add_tangent hx0 hT']
    exact hfin
  · rw [add_chord hx (l := L) (by rw [C1]; grind)]
    exact hfin

/-- The parabola through three points with distinct abscissae, when they are not on a line
(`P1 + P2 ≠ −P3`). -/
theorem parabola_of_three {x1 y1 x2 y2 x3 y3 : K} (h1 : OnCurve (.aff x1 y1))
    (h2 : OnCurve (.aff x2 y2)) (h3 : OnCurve (.aff x3 y3))
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hn : add (.aff x1 y1) (.aff x2 y2) ≠ neg (.aff x3 y3)) :
    ∃ c2 c1 c0 w : K, y1 = c2 * x1 * x1 + c1 * x1 + c0 ∧ y2 = c2 * x2 * x2 + c1 * x2 + c0 ∧
      y3 = c2 * x3 * x3 + c1 * x3 + c0 ∧
      c2 + 1 = c2 * c2 * (x1 + x2 + x3 + w) ∧
      c1 * c1 + c1 + a = c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w) ∧
      c0 = c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w) := by
  have hd := add_ne_zero_of_ne h12
  obtain ⟨l, hlm⟩ : ∃ l, l * (x1 + x2) = y1 + y2 := ⟨_, Field.div_mul_cancel hd⟩
  have hS := add_chord (y1 := y1) (y2 := y2) h12 hlm
  have hd3 : (x3 + x1) * (x3 + x2) ≠ 0 :=
    mul_ne_zero' (add_ne_zero_of_ne (Ne.symm h13)) (add_ne_zero_of_ne (Ne.symm h23))
  obtain ⟨c2, hc⟩ : ∃ c2, c2 * ((x3 + x1) * (x3 + x2)) = y3 + y1 + l * (x3 + x1) :=
    ⟨_, Field.div_mul_cancel hd3⟩
  have hc2 : c2 ≠ 0 := by
    intro hc0
    subst hc0
    have hcub := cubic_chord a b x1 y1 x2 y2 l x3 h1 h2 h12 hlm
    have hz : (x3 + x1) * (x3 + x2) * (x3 + (l * l + l + x1 + x2 + a)) = 0 := by
      simp only [OnCurve] at h3; rw [← hcub]; grind
    rcases Field.of_mul_eq_zero hz with hz | hz
    · exact hd3 hz
    · apply hn
      rw [hS]
      simp only [lineAdd, neg, Point.aff.injEq]
      constructor <;> grind
  have hc22 : c2 * c2 ≠ 0 := mul_ne_zero' hc2 hc2
  obtain ⟨u, hu⟩ : ∃ u, u * (c2 * c2) = c2 + 1 := ⟨_, Field.div_mul_cancel hc22⟩
  refine ⟨c2, l + c2 * (x1 + x2), y1 + l * x1 + c2 * x1 * x2, u + (x1 + x2 + x3), ?_⟩
  have hq1 : y1 = c2 * x1 * x1 + (l + c2 * (x1 + x2)) * x1 + (y1 + l * x1 + c2 * x1 * x2) := by
    grind
  have hq2 : y2 = c2 * x2 * x2 + (l + c2 * (x1 + x2)) * x2 + (y1 + l * x1 + c2 * x1 * x2) := by
    grind
  have hq3 : y3 = c2 * x3 * x3 + (l + c2 * (x1 + x2)) * x3 + (y1 + l * x1 + c2 * x1 * x2) := by
    grind
  generalize l + c2 * (x1 + x2) = c1 at hq1 hq2 hq3
  generalize y1 + l * x1 + c2 * x1 * x2 = c0 at hq1 hq2 hq3
  have he3 : c2 + 1 = c2 * c2 * (x1 + x2 + x3 + (u + (x1 + x2 + x3))) := by grind
  generalize u + (x1 + x2 + x3) = w at he3
  have r : ∀ X, OnCurve (.aff X (c2 * X * X + c1 * X + c0)) → (X = x1 ∨ X = x2 ∨ X = x3) →
      (c1 * c1 + c1 + a + c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w)) * X * X
      + (c0 + c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w)) * X
      + (c0 * c0 + b + c2 * c2 * (x1 * x2 * x3 * w)) = 0 := by
    intro X hX hX'
    rw [← quartic_eval a b x1 x2 x3 c2 c1 c0 w X he3]
    exact quartic_root a b x1 x2 x3 c2 c1 c0 w X hX hX'
  obtain ⟨r2, r1, _⟩ := quad_zero _ _ _ x1 x2 x3 h12 h13 h23 (r x1 (hq1 ▸ h1) (.inl rfl))
    (r x2 (hq2 ▸ h2) (.inr (.inl rfl))) (r x3 (hq3 ▸ h3) (.inr (.inr rfl)))
  exact ⟨hq1, hq2, hq3, he3, eq_of_add_eq_zero r2, eq_of_add_eq_zero r1⟩

/-- The parabola tangent to the curve at `P1` (`x1 ≠ 0`) through `P3`, when the tangent does not
pass through `P3` (`2 P1 ≠ −P3`). -/
theorem parabola_of_tangent {x1 y1 x3 y3 : K} (h1 : OnCurve (.aff x1 y1))
    (h3 : OnCurve (.aff x3 y3)) (hx0 : x1 ≠ 0) (h13 : x1 ≠ x3)
    (hn : add (.aff x1 y1) (.aff x1 y1) ≠ neg (.aff x3 y3)) :
    ∃ c2 c1 c0 w : K, y1 = c2 * x1 * x1 + c1 * x1 + c0 ∧ y3 = c2 * x3 * x3 + c1 * x3 + c0 ∧
      c2 + 1 = c2 * c2 * (x1 + x1 + x3 + w) ∧
      c1 * c1 + c1 + a = c2 * c2 * (x1 * x1 + x1 * x3 + x1 * w + x1 * x3 + x1 * w + x3 * w) ∧
      c0 = c2 * c2 * (x1 * x1 * x3 + x1 * x1 * w + x1 * x3 * w + x1 * x3 * w) := by
  obtain ⟨l, hlm⟩ : ∃ l, l * x1 = x1 * x1 + y1 :=
    ⟨x1 + y1 / x1, by have := Field.div_mul_cancel (x := y1) hx0; grind⟩
  have hS := add_tangent (y := y1) hx0 hlm
  have hd13 := add_ne_zero_of_ne (Ne.symm h13)
  have hd3 : (x3 + x1) * (x3 + x1) ≠ 0 := mul_ne_zero' hd13 hd13
  obtain ⟨c2, hc⟩ : ∃ c2, c2 * ((x3 + x1) * (x3 + x1)) = y3 + y1 + l * (x3 + x1) :=
    ⟨_, Field.div_mul_cancel hd3⟩
  have hc2 : c2 ≠ 0 := by
    intro hc0
    subst hc0
    have hcub := cubic_tangent a b x1 y1 l x3 h1 hlm
    have hz : (x3 + x1) * (x3 + x1) * (x3 + (l * l + l + x1 + x1 + a)) = 0 := by
      simp only [OnCurve] at h3; rw [← hcub]; grind
    rcases Field.of_mul_eq_zero hz with hz | hz
    · exact hd3 hz
    · apply hn
      rw [hS]
      simp only [lineAdd, neg, Point.aff.injEq]
      constructor <;> grind
  have hc22 : c2 * c2 ≠ 0 := mul_ne_zero' hc2 hc2
  obtain ⟨u, hu⟩ : ∃ u, u * (c2 * c2) = c2 + 1 := ⟨_, Field.div_mul_cancel hc22⟩
  refine ⟨c2, l + c2 * (x1 + x1), y1 + l * x1 + c2 * x1 * x1, u + (x1 + x1 + x3), ?_⟩
  have hq1 : y1 = c2 * x1 * x1 + (l + c2 * (x1 + x1)) * x1 + (y1 + l * x1 + c2 * x1 * x1) := by
    grind
  have hq3 : y3 = c2 * x3 * x3 + (l + c2 * (x1 + x1)) * x3 + (y1 + l * x1 + c2 * x1 * x1) := by
    grind
  have hl : l + c2 * (x1 + x1) = l := by grind
  generalize l + c2 * (x1 + x1) = c1 at hq1 hq3 hl
  generalize y1 + l * x1 + c2 * x1 * x1 = c0 at hq1 hq3
  have he3 : c2 + 1 = c2 * c2 * (x1 + x1 + x3 + (u + (x1 + x1 + x3))) := by grind
  generalize u + (x1 + x1 + x3) = w at he3
  have r : ∀ X, OnCurve (.aff X (c2 * X * X + c1 * X + c0)) → (X = x1 ∨ X = x3) →
      (c1 * c1 + c1 + a + c2 * c2 * (x1 * x1 + x1 * x3 + x1 * w + x1 * x3 + x1 * w + x3 * w)) * X * X
      + (c0 + c2 * c2 * (x1 * x1 * x3 + x1 * x1 * w + x1 * x3 * w + x1 * x3 * w)) * X
      + (c0 * c0 + b + c2 * c2 * (x1 * x1 * x3 * w)) = 0 := by
    intro X hX hX'
    rw [← quartic_eval a b x1 x1 x3 c2 c1 c0 w X he3]
    exact quartic_root a b x1 x1 x3 c2 c1 c0 w X hX (hX'.elim .inl (fun h => .inr (.inr h)))
  have r1 := tangent_coeff x1 y1 x3 c2 c1 c0 w hq1 he3 (by rw [hl]; exact hlm)
  obtain ⟨r2, _⟩ := quad_zero' _ _ _ x1 x3 h13 r1 (r x1 (hq1 ▸ h1) (.inl rfl))
    (r x3 (hq3 ▸ h3) (.inr rfl))
  exact ⟨hq1, hq3, he3, eq_of_add_eq_zero r2, eq_of_add_eq_zero r1⟩

/-! ## Associativity -/

omit [CharTwoCurve K] [DecidableEq K] in
theorem e3_cyc {c2 x1 x2 x3 w : K} (e : c2 + 1 = c2 * c2 * (x1 + x2 + x3 + w)) :
    c2 + 1 = c2 * c2 * (x2 + x3 + x1 + w) := by grind

omit [DecidableEq K] in
theorem e2_cyc {c2 c1 x1 x2 x3 w : K}
    (e : c1 * c1 + c1 + a = c2 * c2 * (x1 * x2 + x1 * x3 + x1 * w + x2 * x3 + x2 * w + x3 * w)) :
    c1 * c1 + c1 + a = c2 * c2 * (x2 * x3 + x2 * x1 + x2 * w + x3 * x1 + x3 * w + x1 * w) := by
  grind

omit [CharTwoCurve K] [DecidableEq K] in
theorem e1_cyc {c2 c0 x1 x2 x3 w : K}
    (e : c0 = c2 * c2 * (x1 * x2 * x3 + x1 * x2 * w + x1 * x3 * w + x2 * x3 * w)) :
    c0 = c2 * c2 * (x2 * x3 * x1 + x2 * x3 * w + x2 * x1 * w + x3 * x1 * w) := by
  grind

omit [CharTwoCurve K] [DecidableEq K] in
theorem eq_neg_comm {P Q : Point K} (h : P = neg Q) : Q = neg P := by
  subst h; simp

omit [CharTwoCurve K] [DecidableEq K] in
theorem aff_ne_neg_of_x_ne {x1 y1 x2 y2 : K} (h : x1 ≠ x2) :
    Point.aff x2 y2 ≠ neg (.aff x1 y1) := by
  intro h'; simp only [neg, Point.aff.injEq] at h'; exact h h'.1.symm

/-- Associativity, so that the points form a group (SEC 1 §2.2.2). -/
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
      rw [add_comm (add _ _) (Point.aff x1 y1), add_comm (Point.aff x2 y2) (Point.aff x1 y1)]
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
    have hx0 : x1 ≠ 0 := by
      intro h0; apply c1; subst h0; rw [neg_aff_zero]
    obtain ⟨c2, c1', c0, w, hq1, hq3, e3, e2, e1⟩ := parabola_of_tangent h1 h3 hx0 x13 c3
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
    have hx0 : x2 ≠ 0 := by
      intro h0; apply c2; subst h0; rw [neg_aff_zero]
    obtain ⟨c2', c1', c0, w, hq2, hq1, e3, e2, e1⟩ :=
      parabola_of_tangent h2 h1 hx0 (Ne.symm x12) c4
    rw [add_comm (Point.aff x1 y1) (add _ _),
      add_add_of_parabola hq2 hq2 hq1 e3 e2 e1 c2 c4, add_comm (Point.aff x1 y1),
      add_add_of_parabola hq2 hq1 hq2 (e3_cyc e3) (e2_cyc e2) (e1_cyc e1)
        (fun h => c1 (eq_neg_comm h)) (by rw [add_comm]; exact c3)]
  obtain ⟨c2', c1', c0, w, hq1, hq2, hq3, e3, e2, e1⟩ :=
    parabola_of_three h1 h2 h3 x12 x13 x23 c3
  rw [add_add_of_parabola hq1 hq2 hq3 e3 e2 e1 c1 c3, add_comm (Point.aff x1 y1),
    add_add_of_parabola hq2 hq3 hq1 (e3_cyc e3) (e2_cyc e2) (e1_cyc e1) c2 c4]

/-! ## López–Dahab `(X : Z)` coordinates

The x-only ladder keeps `x = X/Z`, and `Z = 0` for `O` (López, Dahab, *Fast multiplication on
elliptic curves over GF(2^m) without precomputation*, CHES 1999). -/

/-- `(X : Z)` is the abscissa of `Q`: `Z = 0` and `X ≠ 0` for `O`, `Z ≠ 0` and `X = xZ` for
`(x, y)`. -/
def LdRep (X Z : K) : Point K → Prop
  | .zero => Z = 0 ∧ X ≠ 0
  | .aff x _ => Z ≠ 0 ∧ X = x * Z

theorem ldRep_scale {X Z s : K} {Q : Point K} (h : LdRep X Z Q) (hs : s ≠ 0) :
    LdRep (X * s) (Z * s) Q := by
  cases Q with
  | zero =>
    obtain ⟨h0, hX⟩ := h
    exact ⟨by rw [h0]; grind, mul_ne_zero' hX hs⟩
  | aff x y =>
    obtain ⟨hZ, hX⟩ := h
    exact ⟨mul_ne_zero' hZ hs, by rw [hX]; grind⟩

theorem ldRep_zero_iff {X Z : K} {Q : Point K} (h : LdRep X Z Q) : Z = 0 ↔ Q = .zero := by
  cases Q with
  | zero => exact ⟨fun _ => rfl, fun _ => h.1⟩
  | aff x y => exact ⟨fun h0 => absurd h0 h.1, fun h' => nomatch h'⟩

/-- `MDbl`: `(X⁴ + bZ⁴ : X²Z²)` is `2Q`. -/
theorem ldRep_dbl {X Z X' Z' : K} {Q : Point K} (hQ : OnCurve Q) (h : LdRep X Z Q)
    (hZ' : Z' = X * X * (Z * Z)) (hX' : X' = X * X * (X * X) + Z * Z * (Z * Z) * b) :
    LdRep X' Z' (add Q Q) := by
  cases Q with
  | zero =>
    obtain ⟨h0, hX⟩ := h
    subst h0
    have h4 := mul_ne_zero' (mul_ne_zero' hX hX) (mul_ne_zero' hX hX)
    refine ⟨?_, ?_⟩
    · rw [hZ']; grind
    · rw [hX']; grind
  | aff x y =>
    obtain ⟨hZ, hX⟩ := h
    have hb := CharTwoCurve.b_ne_zero (K := K)
    by_cases hx : x = 0
    · subst hx
      rw [add_self_zero]
      have hZ4 := mul_ne_zero' (mul_ne_zero' (mul_ne_zero' hZ hZ) (mul_ne_zero' hZ hZ)) hb
      exact ⟨by rw [hZ', hX]; grind, by rw [hX', hX]; grind⟩
    · obtain ⟨y', e⟩ := add_self_x hQ hx
      rw [e]
      have hxx := mul_ne_zero' hx hx
      have hd := Field.div_mul_cancel (x := b) hxx
      have hZ'0 : Z' ≠ 0 := by
        rw [hZ', hX]
        have := mul_ne_zero' (mul_ne_zero' (mul_ne_zero' hx hZ) (mul_ne_zero' hx hZ))
          (mul_ne_zero' hZ hZ)
        grind
      refine ⟨hZ'0, ?_⟩
      rw [hX', hZ', hX]
      generalize b / (x * x) = d at hd
      grind

/-- `MAdd`: `((X1Z2 + X2Z1)² px + X1Z2·X2Z1 : (X1Z2 + X2Z1)²)` is `Q1 + Q2` when `Q2 = Q1 + P`,
`P = (px, py)`. -/
theorem ldRep_add {X1 Z1 X2 Z2 X3 Z3 px py : K} {Q1 Q2 : Point K} (h1 : OnCurve Q1)
    (hP : OnCurve (.aff px py)) (hd : Q2 = add Q1 (.aff px py)) (r1 : LdRep X1 Z1 Q1)
    (r2 : LdRep X2 Z2 Q2) (hZ3 : Z3 = (X1 * Z2 + X2 * Z1) * (X1 * Z2 + X2 * Z1))
    (hX3 : X3 = px * Z3 + X1 * Z2 * (X2 * Z1)) :
    LdRep X3 Z3 (add Q1 Q2) := by
  have hdiff : add Q2 (neg Q1) = .aff px py := by
    rw [hd, add_comm Q1, add_neg_cancel hP h1]
  cases Q1 with
  | zero =>
    obtain ⟨h0, hX1⟩ := r1
    subst h0
    rw [zero_add] at hd ⊢
    subst hd
    obtain ⟨hZ2, hX2⟩ := r2
    have hZ3' : Z3 ≠ 0 := by
      rw [hZ3]; have := mul_ne_zero' (mul_ne_zero' hX1 hZ2) (mul_ne_zero' hX1 hZ2); grind
    exact ⟨hZ3', by rw [hX3]; grind⟩
  | aff x1 y1 =>
    obtain ⟨hZ1, hX1⟩ := r1
    cases Q2 with
    | zero =>
      obtain ⟨h0, hX2⟩ := r2
      subst h0
      have hx : x1 = px := by
        by_cases hx : x1 = px
        · exact hx
        · rw [add_of_ne hx] at hd
          simp [lineAdd] at hd
      subst hx
      rw [add_zero]
      have hZ3' : Z3 ≠ 0 := by
        rw [hZ3]; have := mul_ne_zero' (mul_ne_zero' hX2 hZ1) (mul_ne_zero' hX2 hZ1); grind
      exact ⟨hZ3', by rw [hX3, hX1]; grind⟩
    | aff x2 y2 =>
      obtain ⟨hZ2, hX2⟩ := r2
      have h2 : OnCurve (.aff x2 y2) := hd ▸ onCurve_add h1 hP
      by_cases hx : x1 = x2
      · subst hx
        rcases y_eq_or_eq_neg h1 h2 with hy | hy
        · subst hy
          rw [add_neg] at hdiff
          exact nomatch hdiff
        · have hy' : y1 ≠ y2 := by
            intro e; subst e
            have : x1 = 0 := by grind
            subst this
            rw [neg_aff_zero, show y1 = 0 + y1 by grind, ← hy, add_self_zero] at hdiff
            exact nomatch hdiff
          have hx0 : x1 ≠ 0 := by
            intro h0; subst h0; apply hy'; grind
          rw [add_of_ne_y hy']
          refine ⟨by rw [hZ3, hX1, hX2]; grind, ?_⟩
          rw [hX3, hZ3, hX1, hX2]
          have := mul_ne_zero' (mul_ne_zero' (mul_ne_zero' hx0 hZ1) hZ2)
            (mul_ne_zero' (mul_ne_zero' hx0 hZ1) hZ2)
          grind
      · have hd12 := add_ne_zero_of_ne hx
        obtain ⟨l, hl⟩ : ∃ l, l * (x1 + x2) = y1 + y2 := ⟨_, Field.div_mul_cancel hd12⟩
        obtain ⟨l', hl'⟩ : ∃ l', l' * (x2 + x1) = y2 + (x1 + y1) :=
          ⟨_, Field.div_mul_cancel (add_ne_zero_of_ne (Ne.symm hx))⟩
        rw [add_chord hx hl]
        change add (.aff x2 y2) (.aff x1 (x1 + y1)) = _ at hdiff
        rw [add_chord (Ne.symm hx) hl'] at hdiff
        simp only [lineAdd, Point.aff.injEq] at hdiff
        obtain ⟨hpx, -⟩ := hdiff
        have hZ3' : Z3 ≠ 0 := by
          rw [hZ3, hX1, hX2]
          have := mul_ne_zero' (mul_ne_zero' (mul_ne_zero' hd12 hZ1) hZ2)
            (mul_ne_zero' (mul_ne_zero' hd12 hZ1) hZ2)
          grind
        refine ⟨hZ3', ?_⟩
        have key : (l * l + l + x1 + x2 + a + (l' * l' + l' + x2 + x1 + a)) * ((x1 + x2) * (x1 + x2))
            = x1 * x2 := by
          clear hZ3' hX3 hZ3 hd h2 h1 hP hpx
          have ht : (l + l') * (x1 + x2) = x1 := by grind
          generalize l + l' = t at ht
          have : l' = l + t := by grind
          subst this
          grind
        rw [hX3, hZ3, hX1, hX2, ← hpx]
        generalize l * l + l + x1 + x2 + a = x3 at key ⊢
        generalize l' * l' + l' + x2 + x1 + a = p at key ⊢
        clear hZ3' hX3 hZ3 hd h2 h1 hP hpx hl hl'
        grind

/-- `MAdd` when `Q1 = Q2 + P`: the formulas are symmetric. -/
theorem ldRep_add' {X1 Z1 X2 Z2 X3 Z3 px py : K} {Q1 Q2 : Point K} (h2 : OnCurve Q2)
    (hP : OnCurve (.aff px py)) (hd : Q1 = add Q2 (.aff px py)) (r1 : LdRep X1 Z1 Q1)
    (r2 : LdRep X2 Z2 Q2) (hZ3 : Z3 = (X1 * Z2 + X2 * Z1) * (X1 * Z2 + X2 * Z1))
    (hX3 : X3 = px * Z3 + X1 * Z2 * (X2 * Z1)) :
    LdRep X3 Z3 (add Q1 Q2) := by
  rw [add_comm]
  exact ldRep_add h2 hP hd r2 r1 (by rw [hZ3]; grind) (by rw [hX3]; grind)

/-- `Mxy`: from `(X1 : Z1)` of `Q` and `(X2 : Z2)` of `Q + P`, both affine, and `w = 1/(px Z1 Z2)`,
`Q = (x', y')` with `x' = X1 px Z2 w` and `y' = py + (px + x')((py + px²) Z1Z2 + (X1 + px Z1)(px Z2 +
X2)) w`. -/
theorem ldRep_post {X1 Z1 X2 Z2 px py w x' y' : K} {Q : Point K} (hQ : OnCurve Q)
    (hP : OnCurve (.aff px py)) (r1 : LdRep X1 Z1 Q) (r2 : LdRep X2 Z2 (add Q (.aff px py)))
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (hw : w * (px * (Z1 * Z2)) = 1)
    (hx' : x' = X1 * (px * Z2) * w)
    (hy' : y' = py + (px + x') * (((py + px * px) * (Z1 * Z2) + (X1 + px * Z1) * (px * Z2 + X2)) * w)) :
    Q = .aff x' y' := by
  cases Q with
  | zero => exact absurd r1.1 hZ1
  | aff x1 y1 =>
    obtain ⟨-, hX1⟩ := r1
    have hpx : px ≠ 0 := by intro h0; subst h0; grind
    have hx1 : x' = x1 := by rw [hx', hX1]; grind
    subst hx1
    by_cases hx : x' = px
    · subst hx
      rcases y_eq_or_eq_neg hQ hP with hy | hy
      · subst hy
        simp only [Point.aff.injEq, true_and]
        rw [hy']; grind
      · have : add (.aff x' y1) (.aff x' py) = .zero := by
          rw [add_comm]
          have := add_neg (Point.aff x' py)
          rwa [show neg (Point.aff x' py) = .aff x' y1 by simp only [neg, hy]] at this
        rw [this] at r2
        exact absurd r2.1 hZ2
    · obtain ⟨l, hl⟩ : ∃ l, l * (x' + px) = y1 + py :=
        ⟨_, Field.div_mul_cancel (add_ne_zero_of_ne hx)⟩
      rw [add_chord hx hl] at r2
      obtain ⟨-, hX2⟩ := r2
      simp only [OnCurve] at hQ hP
      simp only [Point.aff.injEq, true_and]
      rw [hy', hX1, hX2]
      have key : y1 * px = py * px + (px + x') * ((py + px * px)
          + (x' + px) * (px + (l * l + l + x' + px + a))) := by
        have hd := add_ne_zero_of_ne hx
        grind
      generalize l * l + l + x' + px + a = x2 at key
      clear hX1 hX2 hy' hx' hl hQ hP
      have e1 : (py + px * px) * (Z1 * Z2) + (x' * Z1 + px * Z1) * (px * Z2 + x2 * Z2)
          = (py + px * px + (x' + px) * (px + x2)) * (Z1 * Z2) := by grind
      rw [e1]
      generalize py + px * px + (x' + px) * (px + x2) = K at key
      have hv : Z1 * Z2 * w * px = 1 := by grind
      generalize Z1 * Z2 * w = v at hv
      grind

/-! ## Scalar multiplication -/

/-- `[n]P`: `[0]P = O`, `[n+1]P = [n]P + P`. -/
def smul : Nat → Point K → Point K
  | 0, _ => .zero
  | n + 1, P => add (smul n P) P

@[simp] theorem smul_zero_left (P : Point K) : smul 0 P = .zero := rfl

theorem smul_succ (n : Nat) (P : Point K) : smul (n + 1) P = add (smul n P) P := rfl

@[simp] theorem smul_one (P : Point K) : smul 1 P = P := by simp [smul]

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

end Binary

end Spec.EcGroup
