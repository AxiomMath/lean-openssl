module

public import Curve25519Theorems
public import PrimeField
public import EcGroupEdwards
public import EcGroupMont
import all Curve25519
import all Curve25519Theorems

/-!
# GF(2^255 - 19) and edwards25519 as a group

spec/curves/curve25519's field as `theory/primefield/`'s `GF25519`, and edwards25519 as a
twisted Edwards group of `theory/ecgroup/`.
-/

namespace Spec.Curve25519

/-- Table 1's `d`, as a number. -/
@[expose] public def dCurve : Nat := Edwards25519.d.val

/-- The x-coordinate of Table 1's `B`, as a number. -/
@[expose] public def baseX : Nat := Edwards25519.basePoint.1.val

/-- The y-coordinate of Table 1's `B`, as a number. -/
@[expose] public def baseY : Nat := Edwards25519.basePoint.2.val

/-- The square root of `-1` of RFC 8032 §5.1.1, as a number. -/
@[expose] public def sqrtM1 : Nat := sqrtMinusOne.val

end Spec.Curve25519

/-! ## The prime field `GF(2^255 - 19)` -/

namespace Spec.Curve25519

open Nat (powMod)
open Spec.PrimeField

/-! ## `p = 2^255 - 19` is prime: a Pocklington certificate -/

/-- `p = 2^255 - 19` (RFC 8032 §5.1, RFC 7748 §4.1). -/
@[expose] public def p25519 : Nat := p

/-- `2^255 - 19` is prime. -/
public theorem p25519_prime : IsPrime p25519 := by
  have h31 := IsPrime.of_trial 31 (by decide)
  have h107 := IsPrime.of_trial 107 (by decide)
  have h127 := IsPrime.of_trial 127 (by decide)
  have h223 := IsPrime.of_trial 223 (by decide)
  have h4153 := IsPrime.of_trial 4153 (by decide +kernel)
  have h569003 := IsPrime.of_trial 569003 (by decide +kernel)
  have h8574133 := IsPrime.of_trial 8574133 (by decide +kernel)
  have h2773320623 := IsPrime.of_pocklington_powMod 2773320623 [(569003, 2)]
    (by simp [h569003]) (by decide +kernel)
  have h72106336199 := IsPrime.of_pocklington_powMod 72106336199 [(2773320623, 2)]
    (by simp [h2773320623]) (by decide +kernel)
  have h1919519569386763 := IsPrime.of_pocklington_powMod 1919519569386763
    [(8574133, 2), (127, 2)] (by simp [h8574133, h127]) (by decide +kernel)
  have h31757755568855353 := IsPrime.of_pocklington_powMod 31757755568855353
    [(4153, 2), (223, 2), (107, 2), (31, 2)] (by simp [h4153, h223, h107, h31])
    (by decide +kernel)
  have h75445702479781427272750846543864801 :=
    IsPrime.of_pocklington_powMod 75445702479781427272750846543864801
      [(1919519569386763, 2), (72106336199, 2)] (by simp [h1919519569386763, h72106336199])
      (by decide +kernel)
  have hq1 :=
    IsPrime.of_pocklington_powMod
      74058212732561358302231226437062788676166966415465897661863160754340907
      [(75445702479781427272750846543864801, 2), (31757755568855353, 2)]
      (by simp [h75445702479781427272750846543864801, h31757755568855353]) (by decide +kernel)
  exact IsPrime.of_pocklington_powMod p25519
    [(74058212732561358302231226437062788676166966415465897661863160754340907, 2)]
    (by simp [hq1]) (by decide +kernel)

public instance : PrimeModulus p25519 := ⟨p25519_prime⟩

/-- `GF(2^255 - 19)`, a `Lean.Grind.Field`. -/
public abbrev GF25519 : Type := GF p25519

/-! ## The specification's field is `GF25519`: both are `Fin (2^255 - 19)` -/

namespace FieldElement

open Spec.PrimeField.GF

/-- `x` read in `GF25519`: the same residue. -/
@[expose] public def toGF (x : FieldElement) : GF25519 := x

/-- An element of `GF25519` read as a `FieldElement`: the same residue. -/
@[expose] public def ofGF (x : GF25519) : FieldElement := x

theorem ofGF_toGF (x : FieldElement) : ofGF (toGF x) = x := rfl
theorem toGF_ofGF (x : GF25519) : toGF (ofGF x) = x := rfl
public theorem toGF_add (a b : FieldElement) : toGF (a + b) = toGF a + toGF b := rfl
theorem toGF_sub (a b : FieldElement) : toGF (a - b) = toGF a - toGF b := rfl
public theorem toGF_mul (a b : FieldElement) : toGF (a * b) = toGF a * toGF b := rfl
theorem toGF_neg (a : FieldElement) : toGF (-a) = -toGF a := rfl
public theorem toGF_pow (a : FieldElement) (n : Nat) : toGF (a ^ n) = toGF a ^ n := rfl

/-- The specification's inverse is `GF25519`'s. -/
public theorem toGF_inv (x : FieldElement) : toGF x⁻¹ = (toGF x)⁻¹ := by
  by_cases h : x = 0
  · subst h
    rw [show (0 : FieldElement)⁻¹ = 0 by decide +kernel]
    exact (inv_zero' (p := p25519)).symm
  · exact (Spec.PrimeField.GF.inv_eq_pow (p := p25519) (x := toGF x) h).symm

/-- The specification's division is `GF25519`'s. -/
theorem toGF_div (a b : FieldElement) : toGF (a / b) = toGF a / toGF b := by
  show toGF (a * b⁻¹) = toGF a * (toGF b)⁻¹
  rw [← toGF_inv]
  rfl

end FieldElement

open Spec.PrimeField.GF in
/-- `x * x⁻¹ = 1` for every `x ≠ 0`. -/
public theorem mul_inv_cancel {x : FieldElement} (h : x ≠ 0) : x * x⁻¹ = 1 := by
  have e := mul_inv_cancel' (p := p25519) (a := FieldElement.toGF x) h
  rw [← FieldElement.toGF_inv] at e
  exact e

open Spec.PrimeField.GF in
/-- Euler's criterion: if `a` is a square, `x = a^((p+3)/8)` has `x^2 = a` or `x^2 = -a`. -/
theorem candidate_sq_of_square {a t : FieldElement} (ht : t * t = a) :
    a ^ ((p + 3) / 8) * a ^ ((p + 3) / 8) = a
      ∨ a ^ ((p + 3) / 8) * a ^ ((p + 3) / 8) = -a := by
  by_cases ht0 : t = 0
  · subst ht0
    have ha : a = 0 := by rw [← ht]; exact Lean.Grind.Semiring.zero_mul _
    subst ha
    left
    decide +kernel
  · -- `x^4 = a^((p-1)/2) * a^2 = t^(p-1) * a^2 = a^2`, so `x^2 = ±a`.
    have hp : p % 8 = 5 := by decide
    have hfermat : t ^ (p - 1) = 1 := pow_p_sub_one (p := p25519) t ht0
    have hsq : p - 1 = 2 * ((p - 1) / 2) := by omega
    have half : a ^ ((p - 1) / 2) = 1 := by
      rw [← ht, ← Lean.Grind.Semiring.pow_two, ← pow_mul', ← hsq, hfermat]
    generalize hk : (p + 3) / 8 = k
    have e : k + k + (k + k) = (p - 1) / 2 + 2 := by omega
    have key : a ^ k * a ^ k * (a ^ k * a ^ k) = a * a := by
      rw [← Lean.Grind.Semiring.pow_add, ← Lean.Grind.Semiring.pow_add, e, Lean.Grind.Semiring.pow_add, half,
        Lean.Grind.Semiring.pow_two, Lean.Grind.Semiring.one_mul]
    exact sq_eq_sq (p := p25519) key

/-- RFC 8032 §5.1.1's square root fails exactly on non-squares. -/
public theorem squareRoot?_eq_none_iff (a : FieldElement) :
    squareRoot? a = none ↔ ∀ x : FieldElement, x * x ≠ a := by
  constructor
  · intro h t ht
    have hc := candidate_sq_of_square ht
    dsimp only [squareRoot?] at h
    generalize a ^ ((p + 3) / 8) = x at h hc
    simp only [Lean.Grind.Semiring.pow_two] at h
    split at h
    · cases h
    · split at h
      · cases h
      · next h1 h2 => rcases hc with hc | hc <;> contradiction
  · intro h
    cases hs : squareRoot? a with
    | none => rfl
    | some x => exact absurd (squareRoot?_eq_some hs) (h x)

end Spec.Curve25519

/-! ## edwards25519 as a group, and its base point -/

namespace Spec.Curve25519

open Spec.PrimeField Spec.PrimeField.GF Spec.EcGroup
open FieldElement (toGF ofGF toGF_mul toGF_div ofGF_toGF)

/-- `Nat.powMod b e p`, read in `GF p`, is the power `b ^ e`. -/
private theorem natCast_powMod {p : Nat} [NeZero p] (b e : Nat) :
    ((Nat.powMod b e p : Nat) : GF p) = (b : GF p) ^ e := by
  rw [Nat.powMod_def, GF.natCast_mod, Lean.Grind.Semiring.natCast_pow]

/-- `-1` as a `Nat` below `p`. -/
theorem cast_p_sub_one : ((p - 1 : Nat) : GF25519) = -1 := by
  decide +kernel

/-- `sqrtM1` squares to `-1`. -/
public theorem sqrtM1_mul_self : (sqrtM1 : GF25519) * (sqrtM1 : GF25519) = -1 := by
  decide +kernel

theorem dCurve_ne_zero : (dCurve : GF25519) ≠ 0 := by
  decide +kernel

/-- `d` is not a square (Euler's criterion). -/
public theorem dCurve_nonsquare : ∀ t : GF25519, t * t ≠ (dCurve : GF25519) := by
  intro t ht
  have ht0 : t ≠ 0 := by
    intro h; rw [h, Lean.Grind.Semiring.zero_mul] at ht; exact dCurve_ne_zero ht.symm
  have h1 : (dCurve : GF25519) ^ ((p - 1) / 2) = 1 := by
    rw [← ht, mul_pow', ← Lean.Grind.Semiring.pow_add,
      show (p - 1) / 2 + (p - 1) / 2 = p25519 - 1 by decide, pow_p_sub_one t ht0]
  have h2 : (dCurve : GF25519) ^ ((p - 1) / 2) = -1 := by
    rw [← natCast_powMod (p := p25519),
      show Nat.powMod dCurve ((p - 1) / 2) p25519 = p - 1 by decide +kernel, cast_p_sub_one]
  rw [h1] at h2
  have : (2 : GF25519) = 0 := by grind
  exact two_ne_zero (by decide) this

/-- edwards25519: `-x^2 + y^2 = 1 + d x^2 y^2` over `GF(2^255 - 19)`. -/
public instance : EdwardsCurve GF25519 where
  d := (dCurve : GF25519)
  i := (sqrtM1 : GF25519)
  i_mul_i := sqrtM1_mul_self
  d_nonsquare := dCurve_nonsquare
  two_ne_zero := two_ne_zero (by decide)

public theorem base_on_curve :
    -((baseX : GF25519) * (baseX : GF25519)) + (baseY : GF25519) * (baseY : GF25519)
      = 1 + (dCurve : GF25519) * ((baseX : GF25519) * (baseX : GF25519))
          * ((baseY : GF25519) * (baseY : GF25519)) := by
  decide +kernel

/-- Table 1's base point `B`, as a point of the curve. -/
@[expose]
public def basePoint : Edwards.Point GF25519 := ⟨(baseX : GF25519), (baseY : GF25519), base_on_curve⟩

/-! ## The specification's edwards25519 is this group -/

/-- The instance's `d` is the specification's (Table 1's) `d`. -/
theorem edwardsCurve_d : EdwardsCurve.d (K := GF25519) = toGF Edwards25519.d := by
  decide +kernel

/-- Table 1's `d` is not a square. -/
public theorem Edwards25519.d_nonsquare (t : FieldElement) : t * t ≠ Edwards25519.d := fun h =>
  dCurve_nonsquare (toGF t) (by rw [← toGF_mul, h]; exact edwardsCurve_d.symm)

/-- `Edwards25519.OnCurve` unfolded. -/
public theorem Edwards25519.onCurve_def (x y : FieldElement) :
    Edwards25519.OnCurve (x, y)
      ↔ Edwards25519.a * x ^ 2 + y ^ 2 = 1 + Edwards25519.d * x ^ 2 * y ^ 2 := Iff.rfl

/-- The specification's equation, written as `Edwards.Point`'s (`a = -1`). -/
theorem onCurve_iff_mul (x y : FieldElement) :
    Edwards25519.OnCurve (x, y)
      ↔ -(x * x) + y * y = 1 + Edwards25519.d * (x * x) * (y * y) := by
  rw [Edwards25519.onCurve_def, Lean.Grind.Semiring.pow_two, Lean.Grind.Semiring.pow_two]
  have ha : Edwards25519.a = -1 := rfl
  rw [ha]
  constructor <;> intro h <;> rw [← h] <;> grind

/-- `Edwards25519.add` unfolded. -/
theorem Edwards25519.add_def (x1 y1 x2 y2 : FieldElement) :
    Edwards25519.add (x1, y1) (x2, y2)
      = ((x1 * y2 + x2 * y1) / (1 + Edwards25519.d * x1 * x2 * y1 * y2),
        (y1 * y2 - Edwards25519.a * x1 * x2) / (1 - Edwards25519.d * x1 * x2 * y1 * y2)) := by rfl

/-- A point of the specification's edwards25519 as an `Edwards.Point`. -/
@[expose]
public def ofSpec (P : FieldElement × FieldElement) (h : Edwards25519.OnCurve P) : Edwards.Point GF25519 :=
  ⟨toGF P.1, toGF P.2, by rw [edwardsCurve_d]; exact (onCurve_iff_mul P.1 P.2).mp h⟩

/-- An `Edwards.Point` as a pair of the specification's field elements. -/
@[expose]
public def toSpec (P : Edwards.Point GF25519) : FieldElement × FieldElement := (ofGF P.x, ofGF P.y)

public theorem onCurve_toSpec (P : Edwards.Point GF25519) : Edwards25519.OnCurve (toSpec P) :=
  (onCurve_iff_mul (ofGF P.x) (ofGF P.y)).mpr (by have h := P.on_curve; rw [edwardsCurve_d] at h; exact h)

public theorem toSpec_ofSpec (P : FieldElement × FieldElement) (h : Edwards25519.OnCurve P) :
    toSpec (ofSpec P h) = P := rfl

public theorem ofSpec_toSpec (P : Edwards.Point GF25519) : ofSpec (toSpec P) (onCurve_toSpec P) = P := rfl

/-- The specification's `add` is `theory/ecgroup/`'s group law, on points of the curve. -/
theorem add_eq_ofSpec (P Q : FieldElement × FieldElement)
    (hP : Edwards25519.OnCurve P) (hQ : Edwards25519.OnCurve Q) :
    Edwards25519.add P Q = toSpec (Edwards.add (ofSpec P hP) (ofSpec Q hQ)) := by
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  have ha : Edwards25519.a = -1 := rfl
  have ex : x1 * y2 + x2 * y1 = x1 * y2 + y1 * x2 := by grind
  have ey : y1 * y2 - Edwards25519.a * x1 * x2 = y1 * y2 + x1 * x2 := by rw [ha]; grind
  have hx : (Edwards.add (ofSpec (x1, y1) hP) (ofSpec (x2, y2) hQ)).x
      = toGF ((x1 * y2 + y1 * x2) / (1 + Edwards25519.d * x1 * x2 * y1 * y2)) := by
    rw [Edwards.add_x, edwardsCurve_d, toGF_div]
    rfl
  have hy : (Edwards.add (ofSpec (x1, y1) hP) (ofSpec (x2, y2) hQ)).y
      = toGF ((y1 * y2 + x1 * x2) / (1 - Edwards25519.d * x1 * x2 * y1 * y2)) := by
    rw [Edwards.add_y, edwardsCurve_d, toGF_div]
    rfl
  rw [Edwards25519.add_def, ex, ey, toSpec, hx, hy, ofGF_toGF, ofGF_toGF]

public theorem toSpec_add (P Q : Edwards.Point GF25519) :
    Edwards25519.add (toSpec P) (toSpec Q) = toSpec (Edwards.add P Q) :=
  add_eq_ofSpec (toSpec P) (toSpec Q) (onCurve_toSpec P) (onCurve_toSpec Q)

/-- The sum of two points of edwards25519 is a point. -/
public theorem Edwards25519.add_onCurve {P Q : FieldElement × FieldElement}
    (hP : Edwards25519.OnCurve P) (hQ : Edwards25519.OnCurve Q) :
    Edwards25519.OnCurve (Edwards25519.add P Q) := by
  rw [add_eq_ofSpec P Q hP hQ]
  exact onCurve_toSpec _

/-- `add` is associative on edwards25519. -/
public theorem Edwards25519.add_assoc {P Q R : FieldElement × FieldElement}
    (hP : Edwards25519.OnCurve P) (hQ : Edwards25519.OnCurve Q) (hR : Edwards25519.OnCurve R) :
    Edwards25519.add (Edwards25519.add P Q) R = Edwards25519.add P (Edwards25519.add Q R) := by
  rw [add_eq_ofSpec P Q hP hQ, add_eq_ofSpec Q R hQ hR, add_eq_ofSpec _ R (onCurve_toSpec _) hR,
    add_eq_ofSpec P _ hP (onCurve_toSpec _)]
  exact congrArg toSpec (Edwards.add_assoc _ _ _)

/-- `(-x, y)` is the inverse of `(x, y)` on edwards25519. -/
public theorem Edwards25519.add_neg {P : FieldElement × FieldElement} (hP : Edwards25519.OnCurve P) :
    Edwards25519.add P (-P.1, P.2) = Edwards25519.neutral := by
  have hn : Edwards25519.OnCurve (-P.1, P.2) := onCurve_toSpec (Edwards.neg (ofSpec P hP))
  have e : ofSpec (-P.1, P.2) hn = Edwards.neg (ofSpec P hP) := rfl
  rw [add_eq_ofSpec P _ hP hn, e, Edwards.add_neg]
  rfl

/-- `basePoint` is the specification's `B`. -/
public theorem toSpec_basePoint : toSpec basePoint = Edwards25519.basePoint := by decide +kernel

/-- The `u` of the specification's `toMontgomery` is `theory/ecgroup/`'s `Mont.uOf`. -/
public theorem toMontgomery_fst (P : FieldElement × FieldElement) (h : Edwards25519.OnCurve P) :
    toGF (toMontgomery P).1 = Mont.uOf (ofSpec P h) := by
  obtain ⟨x, y⟩ := P
  show toGF ((1 + y) / (1 - y)) = _
  rw [toGF_div]
  rfl

end Spec.Curve25519
