module

public import EcGroupBinary
public import EcGroupTrace

@[expose] public section

/-!
# Halving on a binary curve: the `x` of a half, and the trace test

For `2W = (u, v)` on `y² + xy = x³ + ax² + b`, `W = (x', y')` with `x' ≠ 0` and
`x'² + b/x'² = u` (`halve_x`), so `w = x'²` is a root of `w² + uw + b` (`halve_quad`): one of two
known roots (`quad_roots`), or none where `Tr(b/u²) ≠ 0` (`quad_none`). A point `(x, y)` of the
curve with `x ≠ 0` has `Tr(x + a + b/x²) = 0` (`trace_of_onCurve`: `z = y/x` solves
`z² + z = x + a + b/x²`). With these, a point `T` has no `2^e`-th part when every `x` such a part
could have fails the trace test.
-/

set_option autoImplicit false

namespace Spec.EcGroup.Binary

open Lean.Grind
open CharTwoCurve (a b)
open Spec.EcGroup.Trace (trace trace_eq_zero_of_sq_add')

variable {K : Type} [Field K] [IsCharP K 2] [CharTwoCurve K] [DecidableEq K]

/-- **The `x` of a half**: `W` on the curve with `2W = (u, v)` is `(x', y')` with `x' ≠ 0` and
`x'² + b/x'² = u`. -/
theorem halve_x {W : Point K} (hW : OnCurve W) {u v : K} (h : add W W = .aff u v) :
    ∃ x' y', W = .aff x' y' ∧ x' ≠ 0 ∧ x' * x' + b / (x' * x') = u := by
  cases W with
  | zero => simp [add] at h
  | aff x' y' =>
    by_cases hx : x' = 0
    · subst hx; rw [add_self_zero] at h; cases h
    · obtain ⟨y'', e⟩ := add_self_x hW hx
      rw [e] at h
      simp only [Point.aff.injEq] at h
      exact ⟨x', y', rfl, hx, h.1⟩

/-- `x'² + b/x'² = u` makes `w = x'²` a root of `w² + uw + b`. -/
theorem halve_quad {x' u : K} (hx : x' ≠ 0) (h : x' * x' + b / (x' * x') = u) :
    (x' * x') * (x' * x') + u * (x' * x') + b = 0 := by
  have hxx := mul_ne_zero' hx hx
  have hd := Field.div_mul_cancel (x := b) hxx
  rw [← h]
  grind

/-- **Two roots** of `w² + uw + b`, given one, `w₀`: `w₀` and `w₀ + u`. -/
theorem quad_roots {u w w₀ : K} (hw : w * w + u * w + b = 0) (h₀ : w₀ * w₀ + u * w₀ + b = 0) :
    w = w₀ ∨ w = w₀ + u := by
  have : (w + w₀) * (w + w₀ + u) = 0 := by grind
  rcases Field.of_mul_eq_zero this with e | e
  · left; exact eq_of_add_eq_zero e
  · right; have := eq_of_add_eq_zero e; grind

/-- **No root** of `w² + uw + b`, `u ≠ 0`, where `Tr(b/u²) ≠ 0` (`K = GF(2^m)`). -/
theorem quad_none (m : Nat) (hfrob : ∀ z : K, Nat.repeat (fun z : K => z * z) m z = z) {u : K}
    (hu : u ≠ 0) (htr : trace m (b / (u * u)) ≠ 0) (w : K) : w * w + u * w + b ≠ 0 := by
  intro hw
  apply htr
  apply trace_eq_zero_of_sq_add' m hfrob (z := w / u)
  have huu := mul_ne_zero' hu hu
  have h1 := Field.div_mul_cancel (x := w) hu
  have h2 := Field.div_mul_cancel (x := b) huu
  grind

/-- **The trace test**: a point `(x, y)` of the curve with `x ≠ 0` has `Tr(x + a + b/x²) = 0`. -/
theorem trace_of_onCurve (m : Nat) (hfrob : ∀ z : K, Nat.repeat (fun z : K => z * z) m z = z)
    {x y : K} (h : OnCurve (.aff x y)) (hx : x ≠ 0) : trace m (x + a + b / (x * x)) = 0 := by
  apply trace_eq_zero_of_sq_add' m hfrob (z := y / x)
  simp only [OnCurve] at h
  have hxx := mul_ne_zero' hx hx
  have h1 := Field.div_mul_cancel (x := y) hx
  have h2 := Field.div_mul_cancel (x := b) hxx
  grind

/-- Two square roots of the same element are equal. -/
theorem sq_root_eq {s t w : K} (hs : s * s = w) (ht : t * t = w) : s = t :=
  eq_of_sq_eq (hs.trans ht.symm)

/-- **A half's `x`, from a root**: `2W = (u, v)` and `w₀² + uw₀ + b = 0`, `s₀² = w₀`,
`s₁² = w₀ + u`: `W`'s `x` is `s₀` or `s₁`. -/
theorem halve_cases {W : Point K} (hW : OnCurve W) {u v : K} (h : add W W = .aff u v)
    {w₀ s₀ s₁ : K} (hw₀ : w₀ * w₀ + u * w₀ + b = 0) (hs₀ : s₀ * s₀ = w₀) (hs₁ : s₁ * s₁ = w₀ + u) :
    ∃ y', W = .aff s₀ y' ∨ W = .aff s₁ y' := by
  obtain ⟨x', y', rfl, hx, hu⟩ := halve_x hW h
  refine ⟨y', ?_⟩
  rcases quad_roots (halve_quad hx hu) hw₀ with e | e
  · left; rw [sq_root_eq (s := x') (t := s₀) e hs₀]
  · right; rw [sq_root_eq (s := x') (t := s₁) e hs₁]

/-- **No half** of `(u, v)`, `u ≠ 0`, where `Tr(b/u²) ≠ 0`. -/
theorem halve_none (m : Nat) (hfrob : ∀ z : K, Nat.repeat (fun z : K => z * z) m z = z)
    {W : Point K} (hW : OnCurve W) {u v : K} (h : add W W = .aff u v) (hu : u ≠ 0)
    (htr : trace m (b / (u * u)) ≠ 0) : False := by
  obtain ⟨x', y', rfl, hx, hu'⟩ := halve_x hW h
  exact quad_none m hfrob hu htr _ (halve_quad hx hu')

/-- **No point of the curve with `x = s`** where `Tr(s + a + b/s²) ≠ 0`, `s ≠ 0`. -/
theorem leaf_none (m : Nat) (hfrob : ∀ z : K, Nat.repeat (fun z : K => z * z) m z = z)
    {s y : K} (h : OnCurve (.aff s y)) (hs : s ≠ 0) (htr : trace m (s + a + b / (s * s)) ≠ 0) :
    False :=
  htr (trace_of_onCurve m hfrob h hs)

end Spec.EcGroup.Binary
