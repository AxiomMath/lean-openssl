module

public import X25519Theorems
public import EcGroupMont
public import Curve25519EdwardsTheorems
import all Curve25519
import all Curve25519Theorems
import all X25519

/-!
# X25519 as scalar multiplication, and why both sides agree

`EcGroupMont` proves the x-only ladder correct over any field with a twisted Edwards curve,
and this file reads the specification's ladder in it.
-/

namespace Spec.X25519

open Lean.Grind
open Spec.Curve25519 (GF25519 FieldElement)
open Spec.EcGroup (EdwardsCurve)
open Spec.EcGroup.Edwards
open Spec.EcGroup.Mont

/-- The specification's field element, read in `GF25519`. -/
local notation "fe" => Spec.Curve25519.FieldElement.toGF

/-- `a24 (1 + d) = -d`, the relation that `EcGroupMont` asks for. -/
theorem a24_rel : fe a24 * (1 + EdwardsCurve.d) = -EdwardsCurve.d := by decide +kernel

/-! ## The specification's ladder is `EcGroupMont`'s -/

/-- The specification's ladder state, read in `GF25519`: `swap` as `0`/`1`. -/
@[expose] public def toLS (s : LadderState) : LState GF25519 :=
  ⟨fe s.x_2, fe s.z_2, fe s.x_3, fe s.z_3, if s.swap then 1 else 0⟩

/-- `(k >> t) & 1`, as `lstep` reads it, is `k.testBit t`. -/
theorem div_two_pow_mod_two (k t : Nat) : k / 2 ^ t % 2 = if k.testBit t then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (k / 2 ^ t) (show 2 > 0 by decide)
  by_cases h : k / 2 ^ t % 2 = 1 <;> simp [h] <;> omega

/-- The specification's `ladderStep` is `lstep`. -/
theorem toLS_ladderStep (k : Nat) (x1 : FieldElement) (s : LadderState) (t : Nat) :
    toLS (ladderStep k x1 s t) = lstep (fe a24) (fe x1) k t (toLS s) := by
  rcases s with ⟨x2, z2, x3, z3, sw⟩
  simp only [ladderStep, lstep, div_two_pow_mod_two, Semiring.pow_two]
  cases sw <;> cases k.testBit t <;> rfl

/-- The specification's loop is `lloop`. -/
theorem toLS_foldl (k : Nat) (x1 : FieldElement) (n : Nat) (s : LadderState) :
    toLS ((List.range n).reverse.foldl (ladderStep k x1) s) = lloop (fe a24) (fe x1) k n (toLS s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, lloop.eq_2, ← toLS_ladderStep, ← ih]
    rfl

/-- The specification's `montgomeryLadder` is `lladder`, over 255 bits. -/
theorem toGF_montgomeryLadder (k : Nat) (u : FieldElement) :
    fe (montgomeryLadder k u) = lladder (fe a24) (fe u) k 255 := by
  unfold lladder
  rw [show linit (fe u) = toLS ⟨1, 0, u, 1, false⟩ from rfl, ← toLS_foldl]
  simp only [montgomeryLadder, bits]
  generalize (List.range 255).reverse.foldl (ladderStep k u) ⟨1, 0, u, 1, false⟩ = s
  rcases s with ⟨x2, z2, x3, z3, sw⟩
  cases sw
  · show fe (x2 * z2⁻¹) = fe x2 * (fe z2)⁻¹
    rw [FieldElement.toGF_mul, FieldElement.toGF_inv]
  · show fe (x3 * z3⁻¹) = fe x3 * (fe z3)⁻¹
    rw [FieldElement.toGF_mul, FieldElement.toGF_inv]

/-! ## X25519 is scalar multiplication on the specification's edwards25519 -/

theorem toSpec_zero :
    Spec.Curve25519.toSpec (zero : Point GF25519) = Spec.Curve25519.Edwards25519.neutral := by
  decide +kernel

/-- `P` added `k` times to the neutral point is `smul`. -/
theorem repeat_add_toSpec (k : Nat) (P : Point GF25519) :
    Nat.repeat (fun Q => Spec.Curve25519.Edwards25519.add Q (Spec.Curve25519.toSpec P)) k
        Spec.Curve25519.Edwards25519.neutral
      = Spec.Curve25519.toSpec (smul k P) := by
  induction k with
  | zero => exact toSpec_zero.symm
  | succ k ih =>
    rw [smul_succ, ← Spec.Curve25519.toSpec_add, ← ih]
    rfl

/-- RFC 7748 §5: `X25519(k, u(P)) = u([k]P)` for every point `P` of edwards25519. -/
public theorem X25519_toMontgomery (k : Vector UInt8 32) (P : FieldElement × FieldElement)
    (h : Spec.Curve25519.Edwards25519.OnCurve P) :
    X25519 k (encodeUCoordinate (Spec.Curve25519.toMontgomery P).1)
      = encodeUCoordinate (Spec.Curve25519.toMontgomery
          (Nat.repeat (fun Q => Spec.Curve25519.Edwards25519.add Q P) (decodeScalar25519 k)
            Spec.Curve25519.Edwards25519.neutral)).1 := by
  obtain ⟨m, hm, hk⟩ := decodeScalar25519_eq k
  have hlt : decodeScalar25519 k < 2 ^ 255 := by omega
  have hR : Nat.repeat (fun R => Spec.Curve25519.Edwards25519.add R P) (decodeScalar25519 k)
      Spec.Curve25519.Edwards25519.neutral
      = Spec.Curve25519.toSpec (smul (decodeScalar25519 k) (Spec.Curve25519.ofSpec P h)) := by
    rw [← repeat_add_toSpec, Spec.Curve25519.toSpec_ofSpec P h]
  rw [hR]
  unfold X25519
  rw [decodeUCoordinate_encodeUCoordinate]
  congr 1
  show fe (montgomeryLadder _ _) = fe _
  rw [toGF_montgomeryLadder, Spec.Curve25519.toMontgomery_fst P h,
    lladder_eq a24_rel (Spec.Curve25519.ofSpec P h) _ 255 (by decide), Nat.mod_eq_of_lt hlt,
    Spec.Curve25519.toMontgomery_fst _ (Spec.Curve25519.onCurve_toSpec _),
    Spec.Curve25519.ofSpec_toSpec]

/-! ## RFC 7748 §6.1 -/

/-- RFC 7748 §6.1's agreement, for every pair of 32-byte keys. -/
public theorem sharedSecret_agreement (a b : Vector UInt8 32) :
    sharedSecret a (publicKey b) = sharedSecret b (publicKey a) := by
  have key : ∀ x y : Vector UInt8 32, sharedSecret x (publicKey y)
      = encodeUCoordinate (Spec.Curve25519.toMontgomery (Spec.Curve25519.toSpec
          (smul (decodeScalar25519 x * decodeScalar25519 y) Spec.Curve25519.basePoint))).1 := by
    intro x y
    have hB : basePointU
        = encodeUCoordinate (Spec.Curve25519.toMontgomery
            (Spec.Curve25519.toSpec Spec.Curve25519.basePoint)).1 := by
      rw [Spec.Curve25519.toSpec_basePoint, Spec.Curve25519.toMontgomery_basePoint]; rfl
    simp only [sharedSecret, publicKey]
    rw [hB, X25519_toMontgomery y _ (Spec.Curve25519.onCurve_toSpec _), repeat_add_toSpec,
      X25519_toMontgomery x _ (Spec.Curve25519.onCurve_toSpec _), repeat_add_toSpec, ← smul_mul]
  rw [key, key, Nat.mul_comm]

end Spec.X25519
