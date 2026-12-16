module

public import Ed25519
public import Curve25519EdwardsTheorems
import all Block
import all Curve25519
import all Ed25519
import all Endian
import all Notation
import all Sha2
import all X25519

/-!
# Ed25519: theorems and examples for `Ed25519.lean`

Sources:
- Examples: [§7.1](https://www.rfc-editor.org/rfc/rfc8032#section-7.1)
-/

namespace Spec.Ed25519

open Spec.Curve25519 Spec.Endian Spec.Notation
open PointNotation

/-! ## Signing

The theorems and examples check `signatureIsValid` against signing, which the TLS client does not
do.

Sources: [RFC 8032](https://www.rfc-editor.org/rfc/rfc8032):
- `secretScalar`, `publicKey`: [§5.1.5](https://www.rfc-editor.org/rfc/rfc8032#section-5.1.5).
  Steps 2–3 are `decodeScalar25519` of
  [RFC 7748 §5](https://www.rfc-editor.org/rfc/rfc7748#section-5).
- `signature`: [§5.1.6](https://www.rfc-editor.org/rfc/rfc8032#section-5.1.6)
-/

/-- `s`: the lower half of the hash of the private key, pruned and read as a little-endian
integer. -/
public def secretScalar (privateKey : Vector UInt8 32) : Nat :=
  Spec.X25519.decodeScalar25519 ((H privateKey.toList).take 32)

public def publicKey (privateKey : Vector UInt8 32) : Vector UInt8 32 :=
  encode ([secretScalar privateKey]Edwards25519.basePoint)

/-- `prefix` is `h.drop 32`, and `r` and `k` are not reduced modulo `L`, which steps 3 and 5
allow for efficiency only. -/
public def signature (privateKey : Vector UInt8 32) (M : List UInt8) : Vector UInt8 64 :=
  let h := H privateKey.toList
  let s := secretScalar privateKey
  let A := publicKey privateKey
  let r := leValue (H ((h.drop 32).toList ‖ M)).toList
  let R := encode ([r]Edwards25519.basePoint)
  let k := leValue (H (R.toList ‖ A.toList ‖ M)).toList
  let S := (r + k * s) % order
  R ++ (⟨(leFixedBytes 32 ⟨S, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩).toArray,
    by rw [List.size_toArray, length_leFixedBytes]⟩ : Vector UInt8 32)

/-! ## Examples -/

-- §7.1 TEST 1, the public key only: the kernel needs more than 5 GB for the signature, which
-- tests checks on compiled code.
example :
    publicKey #v[0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60, 0xba, 0x84, 0x4a, 0xf4, 0x92, 0xec,
        0x2c, 0xc4, 0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19, 0x70, 0x3b, 0xac, 0x03, 0x1c,
        0xae, 0x7f, 0x60]
      = #v[0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07,
        0x3a, 0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07,
        0x51, 0x1a] := by
  decide +kernel

-- `[0]P` is the neutral point, and `[5]B` is `B` added to itself five times.
example : [0]Edwards25519.basePoint = Edwards25519.neutral
    ∧ [5]Edwards25519.basePoint
      = Edwards25519.basePoint + Edwards25519.basePoint + Edwards25519.basePoint
        + Edwards25519.basePoint + Edwards25519.basePoint := by
  decide +kernel

-- The base point is encoded as `58 66 … 66`: its `y` is `4/5` and its `x` is even.
example : encode Edwards25519.basePoint = #v[0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
      0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
      0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66]
    ∧ Edwards25519.basePoint.2 = 4 / 5
    ∧ decode (encode Edwards25519.basePoint) = some Edwards25519.basePoint := by
  decide +kernel

-- The points with `x = 0`, the failures of steps 1 (`y = p`), 3 (`y = 2`) and 4 (`y = 1`,
-- `x_0 = 1`), and without `strict`, where only step 3 fails.
example : decode (encode Edwards25519.neutral) = some Edwards25519.neutral
    ∧ decode (encode (0, -1)) = some (0, -1)
    ∧ decode ⟨(leFixedBytes 32 ⟨p, by decide⟩).toArray, by decide⟩ = none
    ∧ decode ⟨(leFixedBytes 32 2).toArray, by decide⟩ = none
    ∧ decode ⟨(leFixedBytes 32 ⟨1 + 2 ^ 255, by decide⟩).toArray, by decide⟩ = none
    ∧ decode ⟨(leFixedBytes 32 ⟨p + 1, by decide⟩).toArray, by decide⟩ false
      = some Edwards25519.neutral
    ∧ decode ⟨(leFixedBytes 32 ⟨1 + 2 ^ 255, by decide⟩).toArray, by decide⟩ false
      = some Edwards25519.neutral
    ∧ decode ⟨(leFixedBytes 32 2).toArray, by decide⟩ false = none := by
  decide +kernel

end Spec.Ed25519

/-! ## Ed25519: theorems about the specification -/

namespace Spec.Ed25519

open Spec.Curve25519 hiding cofactor basePoint
open Spec.EcGroup Spec.Endian Spec.Notation PointNotation

/-! ## Points -/

theorem toSpec_inj {P Q : Edwards.Point GF25519} : toSpec P = toSpec Q ↔ P = Q := by
  constructor
  · intro h
    exact Edwards.Point.ext' (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro rfl; rfl

/-- The specification's double-and-add is `theory/ecgroup/`'s `smul`. -/
theorem scalarMul_toSpec (n : Nat) (P : Edwards.Point GF25519) :
    [n](toSpec P) = toSpec (Edwards.smul n P) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [scalarMul]
    by_cases h0 : n = 0
    · subst h0; rw [ite_eq_left rfl, Edwards.smul_zero_left]; rfl
    · rw [ite_eq_right h0]
      dsimp only
      have hadd : ∀ P Q : Edwards.Point GF25519, toSpec P + toSpec Q = toSpec (Edwards.add P Q) :=
        toSpec_add
      rw [ih (n / 2) (by omega), hadd, ← Edwards.smul_add]
      by_cases h2 : n % 2 = 0
      · rw [ite_eq_left h2]; congr 2; omega
      · rw [ite_eq_right h2, hadd, ← Edwards.smul_succ]; congr 2; omega

/-- `[n]` distributes over a sum of points. -/
theorem smul_add_point (n : Nat) (P Q : Edwards.Point GF25519) :
    Edwards.smul n (Edwards.add P Q) = Edwards.add (Edwards.smul n P) (Edwards.smul n Q) := by
  induction n with
  | zero => rw [Edwards.smul_zero_left, Edwards.smul_zero_left, Edwards.smul_zero_left,
      Edwards.add_zero]
  | succ n ih =>
    have comm4 : ∀ a b c d : Edwards.Point GF25519,
        Edwards.add (Edwards.add a b) (Edwards.add c d)
          = Edwards.add (Edwards.add a c) (Edwards.add b d) := by
      intro a b c d
      rw [Edwards.add_assoc, ← Edwards.add_assoc b, Edwards.add_comm b c, Edwards.add_assoc,
        ← Edwards.add_assoc]
    rw [Edwards.smul_succ, Edwards.smul_succ, Edwards.smul_succ, ih, comm4]

set_option maxRecDepth 100000 in
/-- `B` has order `L`. -/
theorem order_smul_basePoint : Edwards.smul order Spec.Curve25519.basePoint = Edwards.zero := by
  have h : [order]Edwards25519.basePoint = Edwards25519.neutral := by decide +kernel
  rw [← toSpec_basePoint, scalarMul_toSpec] at h
  exact toSpec_inj.mp h

/-! ## Decoding -/

/-- The denominator `v` of §5.1.3 is never zero. -/
theorem curveV_ne_zero (y : FieldElement) : Edwards25519.d * y ^ 2 + 1 ≠ 0 := by
  intro h
  have hy : y ≠ 0 := by
    intro hy
    subst hy
    exact absurd h (by decide +kernel)
  have hinv := Spec.Curve25519.mul_inv_cancel hy
  have hi := sqrtMinusOne_mul_self
  apply Edwards25519.d_nonsquare (sqrtMinusOne * y⁻¹)
  simp only [Lean.Grind.Semiring.pow_two] at h
  grind

/-- `x^2 = u/v` is `v x^2 = u`, for the `u` and `v` of a `y`. -/
theorem sq_eq_div_iff (x y : FieldElement) :
    x * x = (y ^ 2 - 1) / (Edwards25519.d * y ^ 2 + 1)
      ↔ (Edwards25519.d * y ^ 2 + 1) * (x * x) = y ^ 2 - 1 := by
  have hinv := Spec.Curve25519.mul_inv_cancel (curveV_ne_zero y)
  have hdiv : (y ^ 2 - 1) / (Edwards25519.d * y ^ 2 + 1)
      = (y ^ 2 - 1) * (Edwards25519.d * y ^ 2 + 1)⁻¹ := rfl
  rw [hdiv]
  generalize Edwards25519.d * y ^ 2 + 1 = v at hinv
  constructor <;> intro h <;> grind

/-- A point `(x, y)` is on the curve exactly when `v x^2 = u`. -/
theorem onCurve_iff_uv (x y : FieldElement) :
    Edwards25519.OnCurve (x, y) ↔ (Edwards25519.d * y ^ 2 + 1) * (x * x) = y ^ 2 - 1 := by
  rw [Edwards25519.onCurve_def]
  have ha : Edwards25519.a = -1 := rfl
  rw [ha]
  simp only [Lean.Grind.Semiring.pow_two]
  constructor <;> intro h <;> grind

/-- For `x ≠ 0`, `-x` and `x` have different parity, as `p` is odd. -/
theorem val_neg_mod_two {x : FieldElement} (hx : x ≠ 0) : (-x).val % 2 ≠ x.val % 2 := by
  have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx (FieldElement.ext h0)
  have hneg : (-x).val = (p - x.val) % p := rfl
  have hodd : ∀ a q : Nat, a < q → q % 2 = 1 → (q - a) % 2 ≠ a % 2 := by omega
  rw [hneg, Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hpos)]
  exact hodd _ _ (FieldElement.val_lt x) (by decide)

/-- `decode` returns a point of the curve whose encoding is the input. -/
theorem decode_eq_some {s : Vector UInt8 32} {P : Point} (h : decode s = some P) :
    Edwards25519.OnCurve P ∧ encode P = s := by
  dsimp only [decode] at h
  generalize hn : leValue s.toList = n at h
  have hnlt : n < 2 ^ 256 := by
    have := leValue_lt s.toList
    rw [Vector.length_toList] at this
    rw [← hn]; exact this
  by_cases hp : p ≤ n % 2 ^ 255
  · rw [ite_eq_left ⟨rfl, hp⟩] at h; exact absurd h (by simp)
  rw [ite_eq_right (fun h => hp h.2)] at h
  have hyv : (((n % 2 ^ 255 : Nat) : FieldElement)).val = n % 2 ^ 255 := by
    rw [FieldElement.val_natCast, Nat.mod_eq_of_lt (Nat.lt_of_not_le hp)]
  generalize ((n % 2 ^ 255 : Nat) : FieldElement) = y at h hyv
  generalize hr : squareRoot? _ = r at h
  cases r with
  | none => exact absurd h (by simp)
  | some x =>
    dsimp only at h
    by_cases h0 : x = 0 ∧ n / 2 ^ 255 = 1
    · rw [ite_eq_left ⟨rfl, h0⟩] at h; exact absurd h (by simp)
    rw [ite_eq_right (fun h => h0 h.2), Option.some.injEq] at h
    subst h
    have hvx := (sq_eq_div_iff x y).1 (squareRoot?_eq_some hr)
    have hx0 : n / 2 ^ 255 < 2 := by omega
    have hsign : (if n / 2 ^ 255 ≠ x.val % 2 then -x else x).val % 2 = n / 2 ^ 255 := by
      by_cases hne : n / 2 ^ 255 ≠ x.val % 2
      · rw [ite_eq_left hne]
        have hx : x ≠ 0 := fun hx => by
          subst hx
          exact h0 ⟨rfl, by have : (0 : FieldElement).val % 2 = 0 := rfl; omega⟩
        have := val_neg_mod_two hx
        omega
      · rw [ite_eq_right hne]; omega
    have hsq : (if n / 2 ^ 255 ≠ x.val % 2 then -x else x)
        * (if n / 2 ^ 255 ≠ x.val % 2 then -x else x) = x * x := by
      split
      · grind
      · rfl
    refine ⟨?_, ?_⟩
    · rw [onCurve_iff_uv, hsq]; exact hvx
    · apply Vector.toList_inj.mp
      generalize (if n / 2 ^ 255 ≠ x.val % 2 then -x else x) = x' at hsign
      show leFixedBytes 32 ⟨y.val + x'.val % 2 * 2 ^ 255, _⟩ = s.toList
      have hv : y.val + x'.val % 2 * 2 ^ 255 = leValue s.toList := by
        rw [hyv, hsign, hn]; exact Nat.mod_add_div' n _
      rw [← leFixedBytes_leValue s.toList]
      exact leFixedBytes_congr (by simp) _ _ hv

/-- `decode` inverts `encode` on the points of the curve, also if it is not strict. -/
theorem decode_encode {P : Point} (h : Edwards25519.OnCurve P) (strict : Bool := true) :
    decode (encode P) strict = some P := by
  obtain ⟨x, y⟩ := P
  have hylt := FieldElement.val_lt y
  have hn : leValue (encode (x, y)).toList = y.val + x.val % 2 * 2 ^ 255 := by
    show leValue (leFixedBytes 32 ⟨y.val + x.val % 2 * 2 ^ 255, _⟩) = _
    rw [leValue_leFixedBytes]
  have hp : p < 2 ^ 255 := by decide
  have hmod : (y.val + x.val % 2 * 2 ^ 255) % 2 ^ 255 = y.val := by omega
  have hdiv : (y.val + x.val % 2 * 2 ^ 255) / 2 ^ 255 = x.val % 2 := by omega
  have hsq := (sq_eq_div_iff x y).2 ((onCurve_iff_uv x y).1 h)
  unfold decode
  simp only [hn, hmod, hdiv, FieldElement.natCast_val]
  rw [ite_eq_right (fun h => Nat.not_le.mpr hylt h.2)]
  cases hr : squareRoot? ((y ^ 2 - 1) / (Edwards25519.d * y ^ 2 + 1)) with
  | none => exact absurd hsq ((squareRoot?_eq_none_iff _).1 hr x)
  | some r =>
    have hrr : r * r = x * x := (squareRoot?_eq_some hr).trans hsq.symm
    have hval0 : (0 : FieldElement).val % 2 = 0 := rfl
    dsimp only
    have hcases : r = x ∨ r = -x := Spec.PrimeField.GF.sq_eq_sq (p := p25519) hrr
    rcases hcases with hrx | hrx
    · subst hrx
      rw [ite_eq_right (fun ⟨_, h0, h1⟩ => by subst h0; omega), ite_eq_right (by simp)]
    · subst hrx
      have hnz : ¬ (-x = 0 ∧ x.val % 2 = 1) := fun ⟨h0, h1⟩ => by
        have : x = 0 := by grind
        subst this; omega
      rw [ite_eq_right (fun h => hnz h.2)]
      by_cases hx : x = 0
      · subst hx
        have h0 : (-(0 : FieldElement)) = 0 := by grind
        simp only [h0, ite_self]
      · have hnn : - -x = x := by grind
        rw [ite_eq_left (Ne.symm (val_neg_mod_two hx)), hnn]

/-- `decode` is the partial inverse of `encode` on the points of the curve. -/
public theorem decode_eq_some_iff {s : Vector UInt8 32} {P : Point} :
    decode s = some P ↔ Edwards25519.OnCurve P ∧ encode P = s :=
  ⟨decode_eq_some, fun ⟨h, he⟩ => he ▸ decode_encode h⟩

/-! ## Signatures -/

/-- `[n]B` depends on `n` modulo `L` only. -/
theorem scalarMul_base_mod (n : Nat) :
    [n % order]Edwards25519.basePoint = [n]Edwards25519.basePoint := by
  rw [← toSpec_basePoint, scalarMul_toSpec, scalarMul_toSpec]
  exact congrArg toSpec (Edwards.smul_congr_mod order_smul_basePoint (Nat.mod_mod _ _))

/-- A signature made as in §5.1.6 from any `r` and `s` is valid under `A = [s]B`. -/
theorem signatureIsValid_of (r s h : Nat) (M : List UInt8) (R A : Vector UInt8 32)
    (hR : encode ([r]Edwards25519.basePoint) = R) (hA : encode ([s]Edwards25519.basePoint) = A)
    (hh : leValue (H (R.toList ‖ A.toList ‖ M)).toList = h) :
    signatureIsValid A M (R ++ (⟨(leFixedBytes 32 ⟨(r + h * s) % order,
      Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩).toArray,
      by rw [List.size_toArray, length_leFixedBytes]⟩ : Vector UInt8 32)) = true := by
  have hmul (n : Nat) :
      [n]Edwards25519.basePoint = toSpec (Edwards.smul n Spec.Curve25519.basePoint) := by
    rw [← toSpec_basePoint, scalarMul_toSpec]
  have hdecode (n : Nat) (strict : Bool) :
      decode (encode ([n]Edwards25519.basePoint)) strict = some ([n]Edwards25519.basePoint) :=
    decode_encode (by rw [hmul]; exact onCurve_toSpec _) strict
  have hdR : decode R = some ([r]Edwards25519.basePoint) := hR ▸ hdecode r true
  have hdA : decode A false = some ([s]Edwards25519.basePoint) := hA ▸ hdecode s false
  have hadd (P Q : Edwards.Point GF25519) : toSpec P + toSpec Q = toSpec (Edwards.add P Q) :=
    toSpec_add P Q
  have hS : leValue (Vector.toList (⟨(leFixedBytes 32 ⟨(r + h * s) % order,
      Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩).toArray,
      by rw [List.size_toArray, length_leFixedBytes]⟩ : Vector UInt8 32)) = (r + h * s) % order :=
    leValue_leFixedBytes 32 _
  generalize (⟨(leFixedBytes 32 ⟨(r + h * s) % order,
      Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩).toArray,
      by rw [List.size_toArray, length_leFixedBytes]⟩ : Vector UInt8 32) = S at hS ⊢
  have htake : (R ++ S).take 32 = R := by
    apply Vector.toList_inj.mp
    rw [Vector.toList_take, Vector.toList_append, List.take_left' (by simp)]
  have hdrop : (R ++ S).drop 32 = S := by
    apply Vector.toList_inj.mp
    rw [Vector.toList_drop, Vector.toList_append, List.drop_left' (by simp)]
  unfold signatureIsValid
  rw [htake, hdrop, hdR, hdA]
  dsimp only
  rw [hh, hS]
  simp only [Nat.mod_lt _ (show 0 < order by decide), decide_true, Bool.true_and,
    decide_eq_true_eq]
  rw [scalarMul_base_mod]
  simp only [hmul, scalarMul_toSpec, hadd, ← Edwards.smul_mul, ← Edwards.smul_add]
  have hk : r + h * s = r + h % order * s + order * (h / order * s) := by
    conv => lhs; rw [← Nat.mod_add_div h order]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  exact congrArg toSpec (Edwards.smul_congr_mod order_smul_basePoint (by
    rw [hk, Nat.add_mul_mod_self_left]))

/-- §5.1.7's group equation accepts §5.1.6's signature. -/
public theorem signatureIsValid_signature (k : Vector UInt8 32) (M : List UInt8) :
    signatureIsValid (publicKey k) M (signature k M) = true :=
  signatureIsValid_of _ (secretScalar k) _ M _ _ rfl rfl rfl

end Spec.Ed25519
