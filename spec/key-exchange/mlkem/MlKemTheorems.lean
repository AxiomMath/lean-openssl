module

public import MlKem
public import MlKemAuxiliaryTheorems
import all MlKem
import all MlKemAuxiliary
import all Block
import all CeilDiv
import all Notation
import all Padding
import all Sha3

/-!
# ML-KEM: theorems and examples for `MlKem.lean`

Sources:
- Examples: §8, Table 3
-/

namespace Spec.Fips203

open Spec.Notation

/-! ## Encapsulation, and the other parameter sets

The theorems check decapsulation against encapsulation, which the TLS client does not do, and
the examples check the lengths of all three parameter sets.

Sources: [FIPS 203](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf):
- `ML_KEM_512`, `ML_KEM_1024`: §8, Table 2
- `Encaps_internal`: §6, Alg. 17
- `checkEncapsulationKey`: §7.2, the input checks; `Encaps`: §7.2, Alg. 20
-/

public def ML_KEM_512 : ParameterSet := ⟨2, 3, 2, 10, 4⟩

public def ML_KEM_1024 : ParameterSet := ⟨4, 2, 2, 11, 5⟩

/-- `(K, c)`. -/
def Encaps_internal (P : ParameterSet) (ek : Vector UInt8 (ekLength P))
    (m : Vector UInt8 32) : Option (Vector UInt8 32 × Vector UInt8 (ciphertextLength P)) := do
  let (K, r) := G (m ‖ H ek)
  let c ← KPKE.Encrypt P ek m r
  return (K, c)

/-- The type check (the length) and the modulus check: `ek`, or `none`. -/
public def checkEncapsulationKey (P : ParameterSet) (ek : List UInt8) :
    Option (Vector UInt8 (ekLength P)) :=
  if h : ek.length = ekLength P then
    let ek' : Vector UInt8 (ekLength P) := ⟨ek.toArray, by simp [h]⟩
    let t := subarray ek' 0 (384 * P.k) (by unfold ekLength; omega)
    if flattenBlocks (((blocks t).map ByteDecode₁₂).map ByteEncode₁₂) = t then some ek' else none
  else none

/-- With its random `m` as an argument. -/
public def Encaps (P : ParameterSet) (ek : List UInt8) (m : Vector UInt8 32) :
    Option (Vector UInt8 32 × Vector UInt8 (ciphertextLength P)) := do
  let ek ← checkEncapsulationKey P ek
  Encaps_internal P ek m

/-! ## Theorems -/

/-- Every coefficient of `e` is at most `831 = ⌈q/4⌋ − 1` from 0, so that `Compress₁` rounds
`Decompress₁(b) + e` back to `b`. -/
public def NoiseSmall (e : Rq) : Prop := ∀ (i : Nat) (hi : i < 256), e[i].val ≤ 831 ∨ (-e[i]).val ≤ 831

/-- `ML-KEM.Decaps` undoes `ML-KEM.Encaps` when the noise in `K-PKE.Decrypt` is small. -/
public theorem Decaps_Encaps (P : ParameterSet) (d z m : Vector UInt8 32)
    (ek : Vector UInt8 (ekLength P)) (dk : Vector UInt8 (dkLength P))
    (hkg : KeyGen_internal P d z = some (ek, dk))
    (K : Vector UInt8 32) (c : Vector UInt8 (ciphertextLength P))
    (hen : Encaps P ek.toList m = some (K, c))
    (hnoise : NoiseSmall (KPKE.decryptionValue P
      (subarray dk 0 (384 * P.k) (by unfold dkLength; omega)) c -
      (ByteDecode 1 m).map (Decompress 1))) :
    Decaps P dk.toList c.toList = some K := by
  -- The generated `dk` holds `ek` and `H(ek)`.
  obtain ⟨hek, hh⟩ : subarray dk (384 * P.k) (384 * P.k + 32) (by unfold dkLength; omega) = ek ∧
      subarray dk (768 * P.k + 32) 32 (by unfold dkLength; omega) = H ek := by
    unfold KeyGen_internal at hkg
    cases hk : KPKE.KeyGen P d with
    | none => rw [hk] at hkg; cases hkg
    | some p =>
      obtain ⟨ekPKE, dkPKE⟩ := p
      rw [hk] at hkg
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at hkg
      obtain ⟨rfl, rfl⟩ := hkg
      constructor <;> apply Vector.ext <;> intro i hi <;>
        simp only [subarray, Vector.getElem_ofFn, Vector.getElem_cast, Vector.getElem_append] <;>
        repeat' split
      all_goals first | omega | (congr 1; omega)
  -- `ek` passes the checks, so `Encaps` is `Encaps_internal`.
  have hen' : Encaps_internal P ek m = some (K, c) := by
    unfold Encaps at hen
    cases hc : checkEncapsulationKey P ek.toList with
    | none => rw [hc] at hen; cases hen
    | some ek' =>
      rw [hc] at hen
      have : ek' = ek := by
        unfold checkEncapsulationKey at hc
        dsimp only at hc
        split at hc
        · split at hc
          · cases hc; apply Vector.ext; intro i hi; simp
          · cases hc
        · cases hc
      subst this
      exact hen
  -- `(dk, c)` passes the checks.
  have hcheck : checkDecapsulationInput P dk.toList c.toList = some (dk, c) := by
    unfold checkDecapsulationInput
    rw [dite_eq_left (by simp), dite_eq_left (by simp)]
    have hdk : (⟨dk.toList.toArray, by simp⟩ : Vector UInt8 (dkLength P)) = dk := by
      apply Vector.ext; intro i hi; simp
    have hc : (⟨c.toList.toArray, by simp⟩ : Vector UInt8 (ciphertextLength P)) = c := by
      apply Vector.ext; intro i hi; simp
    simp only [hdk, hc, hek, hh, ite_true]
  -- `Compress₁` rounds `Decompress₁(b) + e` back to `b` when `e` is small.
  have compress_one : ∀ (b : Fin (2 ^ (1 : Fin 12).val)) (w : Zq),
      (w - Decompress 1 b).val ≤ 831 ∨ (-(w - Decompress 1 b)).val ≤ 831 → Compress 1 w = b := by
    intro b w hw
    apply Fin.ext
    have hb : b.val < 2 := b.isLt
    have hwq : w.val < 3329 := w.isLt
    have hd : (Decompress 1 b).val = 1665 * b.val := by
      simp only [Decompress, roundedDiv, q]
      rcases (show b.val = 0 ∨ b.val = 1 by omega) with h | h <;> rw [h] <;> decide
    obtain ⟨k, hk⟩ : ∃ k, k = (w - Decompress 1 b).val := ⟨_, rfl⟩
    have e1 : k = (w.val + 3329 - 1665 * b.val) % 3329 := by
      rw [hk, Fin.sub_def, ← hd]
      show (3329 - (Decompress 1 b).val + w.val) % 3329 = _
      have := (Decompress 1 b).isLt
      unfold q at this
      congr 1
      omega
    have e2 : (-(w - Decompress 1 b)).val = (3329 - k) % 3329 := by
      rw [Fin.neg_def, hk]; rfl
    rw [e2, ← hk] at hw
    show (2 * (2 * w.val) + 3329) / (2 * 3329) % 2 = b.val
    generalize w.val = W at *
    generalize b.val = B at *
    rcases (show B = 0 ∨ B = 1 by omega) with rfl | rfl <;> omega
  -- `K-PKE.Decrypt` gives back `m`.
  have hm : KPKE.Decrypt P (subarray dk 0 (384 * P.k) (by unfold dkLength; omega)) c = m := by
    have hw : (KPKE.decryptionValue P (subarray dk 0 (384 * P.k) (by unfold dkLength; omega)) c).map
        (Compress 1) = ByteDecode 1 m := by
      apply Vector.ext
      intro i hi
      have hi' := hnoise i hi
      simp only [Vector.getElem_sub, Vector.getElem_map] at hi' ⊢
      exact compress_one _ _ hi'
    rw [KPKE.Decrypt, hw]
    exact (ByteDecode_ByteEncode 1).2 m
  unfold Decaps
  rw [hcheck]
  simp only [Option.bind_eq_bind, Option.bind_some]
  unfold Encaps_internal at hen'
  unfold Decaps_internal
  simp only [hek, hh, hm]
  generalize G (m ‖ H ek) = Kr at hen' ⊢
  obtain ⟨K₀, r₀⟩ := Kr
  cases hc : KPKE.Encrypt P ek m r₀ with
  | none => simp [hc] at hen'
  | some c' =>
    simp only [hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hen'
    obtain ⟨rfl, rfl⟩ := hen'
    simp

/-! ## Examples -/

-- Table 3: the lengths of the encapsulation key, the decapsulation key and the ciphertext.
example : (ekLength ML_KEM_512, dkLength ML_KEM_512, ciphertextLength ML_KEM_512) = (800, 1632, 768)
    ∧ (ekLength ML_KEM_768, dkLength ML_KEM_768, ciphertextLength ML_KEM_768) = (1184, 2400, 1088)
    ∧ (ekLength ML_KEM_1024, dkLength ML_KEM_1024, ciphertextLength ML_KEM_1024)
      = (1568, 3168, 1568) := by
  decide

-- A key or a ciphertext that is one byte short fails its type check.
example : checkEncapsulationKey ML_KEM_512 (List.replicate 799 0) = none := by
  unfold checkEncapsulationKey
  rw [dite_eq_right (by rw [List.length_replicate]; decide)]

example (dk : List UInt8) : Decaps ML_KEM_512 dk (List.replicate 767 0) = none := by
  unfold Decaps checkDecapsulationInput
  rw [dite_eq_right (by rw [List.length_replicate]; decide)]
  rfl

end Spec.Fips203
