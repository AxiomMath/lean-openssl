module

public import Curve25519
import all Curve25519

/-!
# curve25519 and edwards25519: theorems and examples for `Curve25519.lean`
-/

namespace Spec.Curve25519

/-! ## The curve equations, the cofactor and the map to curve25519

The theorems check the constants of `Curve25519.lean` and relate the curves; the TLS client does
not use these definitions.

Sources: [RFC 7748 §4.1](https://www.rfc-editor.org/rfc/rfc7748#section-4.1) for `cofactor`,
`Montgomery.A`, `Montgomery.OnCurve`, `sqrtMinus486664` and `toMontgomery`, with `V(P)` from
[erratum 4730](https://www.rfc-editor.org/errata/eid4730); `Edwards25519.OnCurve`: the set `E` in
[RFC 8032 §3](https://www.rfc-editor.org/rfc/rfc8032#section-3).
-/

public def cofactor : Nat := 8

namespace Montgomery

public def A : FieldElement := 486662

/-- curve25519: `v^2 = u^3 + A*u^2 + u`. -/
@[expose] public def OnCurve (P : FieldElement × FieldElement) : Prop :=
  let (u, v) := P
  v ^ 2 = u ^ 3 + A * u ^ 2 + u

public instance : DecidablePred OnCurve := fun ⟨u, v⟩ =>
  inferInstanceAs (Decidable (v ^ 2 = u ^ 3 + A * u ^ 2 + u))

end Montgomery

namespace Edwards25519

/-- edwards25519: `a * x^2 + y^2 = 1 + d * x^2 * y^2`. -/
@[expose] public def OnCurve (P : FieldElement × FieldElement) : Prop :=
  let (x, y) := P
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

public instance : DecidablePred OnCurve := fun ⟨x, y⟩ =>
  inferInstanceAs (Decidable (a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2))

end Edwards25519

/-- `sqrt(-486664)`: RFC 7748 does not say which root, and with this one (the even one) the
map takes edwards25519's base point to curve25519's. -/
def sqrtMinus486664 : FieldElement :=
  6853475219497561581579357271197624642482790079785650197046958215289687604742

public def toMontgomery (P : FieldElement × FieldElement) : FieldElement × FieldElement :=
  let (x, y) := P
  let u := (1 + y) / (1 - y)
  (u, sqrtMinus486664 * u / x)

/-! ## Theorems -/

/-- `sqrtMinusOne` is a square root of `-1`. -/
public theorem sqrtMinusOne_mul_self : sqrtMinusOne * sqrtMinusOne = -1 := by decide +kernel

/-- What `squareRoot?` returns is a square root. -/
public theorem squareRoot?_eq_some {a x : FieldElement} (h : squareRoot? a = some x) : x * x = a := by
  dsimp only [squareRoot?] at h
  generalize a ^ ((p + 3) / 8) = y at h
  simp only [Lean.Grind.Semiring.pow_two] at h
  have hi := sqrtMinusOne_mul_self
  split at h
  · next h1 => rw [← Option.some.inj h]; exact h1
  · split at h
    · next h2 => rw [← Option.some.inj h]; grind
    · cases h

/-- edwards25519's base point is on edwards25519. -/
public theorem Edwards25519.basePoint_onCurve : Edwards25519.OnCurve Edwards25519.basePoint := by
  decide +kernel

/-- curve25519's base point is on curve25519. -/
public theorem Montgomery.basePoint_onCurve : Montgomery.OnCurve Montgomery.basePoint := by
  decide +kernel

/-- `toMontgomery` takes edwards25519's base point to curve25519's. -/
public theorem toMontgomery_basePoint : toMontgomery Edwards25519.basePoint = Montgomery.basePoint := by
  decide +kernel

namespace Edwards25519

/-- `(0, 1)` is neutral for `add`, on every pair. -/
public theorem add_neutral (P : FieldElement × FieldElement) : add P neutral = P := by
  obtain ⟨x, y⟩ := P
  have hinv : (1 : FieldElement)⁻¹ = 1 := Lean.Grind.Semiring.one_pow _
  show ((x * 1 + 0 * y) * (1 + d * x * 0 * y * 1)⁻¹,
      (y * 1 - a * x * 0) * (1 - d * x * 0 * y * 1)⁻¹) = (x, y)
  rw [show 1 + d * x * 0 * y * 1 = 1 by grind, show 1 - d * x * 0 * y * 1 = 1 by grind, hinv]
  clear hinv
  congr 1 <;> grind

/-- `add` is commutative. -/
public theorem add_comm (P Q : FieldElement × FieldElement) : add P Q = add Q P := by
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  show (_, _) = (_, _)
  congr 1 <;> congr 1 <;> grind

end Edwards25519

namespace FieldElement

/-- The residue is below `p`. -/
public theorem val_lt (x : FieldElement) : x.val < p := Fin.isLt x

/-- Two field elements are equal when their residues are. -/
public theorem ext {x y : FieldElement} (h : x.val = y.val) : x = y := Fin.ext h

/-- The residue of a natural number is the number modulo `p`. -/
public theorem val_natCast (n : Nat) : (n : FieldElement).val = n % p := by rfl

/-- A field element is the cast of its residue. -/
public theorem natCast_val (x : FieldElement) : (x.val : FieldElement) = x :=
  ext (by rw [val_natCast]; exact Nat.mod_eq_of_lt (val_lt x))

end FieldElement

/-! ## Examples -/

-- Table 1's `L` and `c`.
example : order = 2 ^ 252 + 27742317777372353535851937790883648493 ∧ cofactor = 2 ^ 3 := by
  decide

-- Table 1's `d = -121665/121666`.
example : Edwards25519.d = -121665 / 121666 := by decide +kernel

-- The special case that `squareRoot?` is written for.
example : p % 8 = 5 := by decide

example : (2 : FieldElement) * 2⁻¹ = 1 ∧ (2 : FieldElement)⁻¹.val = (p + 1) / 2
    ∧ (1 : FieldElement) / 2 = 2⁻¹ := by decide +kernel

-- Zero has no inverse, and `0 ^ (p - 2) = 0`.
example : (0 : FieldElement)⁻¹ = 0 := by decide +kernel

-- `x^2 = a` for `9`, `x^2 = -a` for `4` (root `-2`, not `2`) and `-1`, and `2` is not a square.
example : squareRoot? 9 = some 3 ∧ squareRoot? 4 = some (-2)
    ∧ squareRoot? (-1) = some sqrtMinusOne ∧ squareRoot? 2 = none ∧ squareRoot? 0 = some 0 := by
  decide +kernel

example : sqrtMinus486664 * sqrtMinus486664 = -486664 ∧ sqrtMinus486664.val % 2 = 0
    ∧ squareRoot? (-486664) = some sqrtMinus486664 := by decide +kernel

-- `B + B` is a point, and `B + (-B)` is the neutral element.
example : Edwards25519.OnCurve (Edwards25519.add Edwards25519.basePoint Edwards25519.basePoint)
    ∧ Edwards25519.add Edwards25519.basePoint (-Edwards25519.basePoint.1, Edwards25519.basePoint.2)
      = Edwards25519.neutral := by decide +kernel

-- The map divides by zero at the neutral element, and with `0⁻¹ = 0` it gives a point of order
-- two.
example : toMontgomery Edwards25519.neutral = (0, 0) ∧ Montgomery.OnCurve (0, 0) := by
  decide +kernel

end Spec.Curve25519
