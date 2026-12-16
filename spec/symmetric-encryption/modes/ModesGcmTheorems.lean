module

public import ModesGcm
public import ModesTheorems
import all Endian
import all Modes
import all ModesGcm
import all Padding
import all Block
import all CeilDiv
import all ModesTheorems

/-!
# GCM: theorems and examples for `ModesGcm.lean`
-/

namespace Spec.Modes

/-! ## Theorems -/

/-- GCM-AD returns the plaintext of GCM-AE. -/
public theorem gcmAd_gcmAe (ciph : Block → Block) (IV : List UInt8) (hIV : ivLenOk IV.length)
    (A P : List UInt8) (t : Nat) (ht : tagBytesOk t) :
    gcmAd ciph IV hIV A (gcmAe ciph IV hIV A P t ht).1 (gcmAe ciph IV hIV A P t ht).2 t ht
      = some P := by
  have ht16 : t ≤ blockBytes := by simp [tagBytesOk] at ht; simp only [blockBytes]; omega
  simp [gcmAd, gcmAe, gctr, xorOutputBlocks_xorOutputBlocks, tagOf, length_xorOutputBlocks]
  omega

/-- GCM-AD accepts exactly the outputs of GCM-AE, and returns their plaintext. -/
public theorem gcmAd_eq_some_iff (ciph : Block → Block) (IV : List UInt8)
    (hIV : ivLenOk IV.length) (A C T P : List UInt8) (t : Nat) (ht : tagBytesOk t) :
    gcmAd ciph IV hIV A C T t ht = some P ↔ gcmAe ciph IV hIV A P t ht = (C, T) := by
  constructor
  · intro h
    simp only [gcmAd] at h
    split at h
    · rename_i hT
      cases h
      simp [gcmAe, gctr, xorOutputBlocks_xorOutputBlocks, hT.2]
    · cases h
  · intro h
    simpa [h] using gcmAd_gcmAe ciph IV hIV A P t ht

/-- The ciphertext is as long as the plaintext, and the tag is `t` bytes. -/
public theorem gcmAe_length (ciph : Block → Block) (IV : List UInt8) (hIV : ivLenOk IV.length)
    (A P : List UInt8) (t : Nat) (ht : tagBytesOk t) :
    (gcmAe ciph IV hIV A P t ht).1.length = P.length
      ∧ (gcmAe ciph IV hIV A P t ht).2.length = t := by
  have ht16 : t ≤ blockBytes := by simp [tagBytesOk] at ht; simp only [blockBytes]; omega
  constructor
  · exact length_xorOutputBlocks _ P
  · simp only [gcmAe, tagOf, List.length_take, gctr, length_xorOutputBlocks, Vector.length_toList,
      Nat.min_eq_left ht16]

/-! ## Examples -/

open Spec.Notation
open Spec.Block (vectorChunks)
open Spec.Endian (beFixedBytes)

private def exU : Block := ⟨(0x40 :: List.replicate 15 0).toArray, rfl⟩

private def exU127 : Block := ⟨(List.replicate 15 0 ++ [0x01] : List UInt8).toArray, rfl⟩

-- §6.3: `80 00 … 00` is the polynomial `1`, and `u • u¹²⁷ = u¹²⁸ = R`.
example : blockMul ⟨(0x80 :: List.replicate 15 0).toArray, rfl⟩ rBlock = rBlock
    ∧ blockMul exU exU127 = rBlock := by
  decide +kernel

-- `inc₃₂` keeps the first 96 bits.
example : (inc32 ⟨(List.replicate 12 7 ++ List.replicate 4 0xff : List UInt8).toArray, rfl⟩).toList
    = List.replicate 12 7 ++ List.replicate 4 0 := by
  decide +kernel

-- A 96-bit IV gives `J₀ = IV ‖ 0³¹ ‖ 1`, and GCM-AD fails for a changed, short or empty tag.
example :
    let CT := gcmAe id (List.replicate 12 0) (by decide) [] [1, 2] 16 (by decide)
    (j0 (Vector.replicate blockBytes 0) (List.replicate 12 0)).toList = List.replicate 15 0 ++ [1]
      ∧ gcmAd id (List.replicate 12 0) (by decide) [] CT.1 CT.2 16 (by decide) = some [1, 2]
      ∧ gcmAd id (List.replicate 12 0) (by decide) [] CT.1 (CT.2.set 0 0xff) 16 (by decide) = none
      ∧ gcmAd id (List.replicate 12 0) (by decide) [] CT.1 (CT.2.take 15) 16 (by decide) = none
      ∧ gcmAd id (List.replicate 12 0) (by decide) [] CT.1 [] 16 (by decide) = none
      ∧ gcmAd id (List.replicate 12 0) (by decide) [] CT.1 (CT.2.take 1) 1 (by decide)
        = some [1, 2] := by
  decide +kernel

-- IVs of 1 to 128 bytes, tags of 1 to 16 bytes.
example : ivLenOk 0 = false ∧ ivLenOk 1 = true ∧ ivLenOk 128 = true ∧ ivLenOk 129 = false
    ∧ tagBytesOk 0 = false ∧ tagBytesOk 1 = true ∧ tagBytesOk 16 = true
    ∧ tagBytesOk 17 = false := by
  decide

end Spec.Modes
