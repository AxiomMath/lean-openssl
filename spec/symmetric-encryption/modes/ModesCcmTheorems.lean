module

public import ModesCcm
public import ModesTheorems
import all Block
import all Modes
import all ModesCcm
import all Padding
import all CeilDiv
import all Endian
import all ModesTheorems

/-!
# CCM: theorems and examples for `ModesCcm.lean`
-/

namespace Spec.Modes

open Spec.Notation

/-! ## Theorems -/

/-- Decryption-verification returns the payload of generation-encryption, for a payload that
fits `q`. -/
public theorem ccmDecrypt_ccmEncrypt (ciph : Block → Block) (N : List UInt8) (hN : nonceLenOk N.length)
    (A P : List UInt8) (t : Nat) (ht : macBytesOk t)
    (hq : payloadLenFitsQ (qOfNonceLen N.length) P.length = true) :
    ccmDecrypt ciph N hN A (ccmEncrypt ciph N hN A P hq t ht) t ht = some P := by
  have ht : t ≤ blockBytes := by simp [macBytesOk] at ht; simp only [blockBytes]; omega
  have hmac : (macOf ciph N hN A P t).length = t := by
    simp only [macOf, List.length_take, Vector.length_toList]; omega
  have hS : t ≤ (ciph (ctrBlock N hN 0)).toList.length := by
    simp only [Vector.length_toList]; omega
  have hT : (List.zipWith (fun a b : UInt8 => a ⊕ b) (macOf ciph N hN A P t)
      (ciph (ctrBlock N hN 0)).toList).length = t := by
    rw [List.length_zipWith, hmac]; omega
  have hX := length_xorOutputBlocks (fun j => ciph (ctrBlock N hN (j + 1))) P
  have hT' : List.zipWith (fun a b : UInt8 => a ⊕ b)
      (List.zipWith (fun a b : UInt8 => a ⊕ b) (macOf ciph N hN A P t)
        (ciph (ctrBlock N hN 0)).toList) (ciph (ctrBlock N hN 0)).toList
      = macOf ciph N hN A P t := by
    apply List.ext_getElem (by simp only [List.length_zipWith]; omega)
    intro i _ _
    simp [UInt8.xor_assoc]
  simp only [ccmDecrypt, ccmEncrypt, List.length_append, hX, hT, Nat.add_sub_cancel,
    List.take_left' hX, List.drop_left' hX, xorOutputBlocks_xorOutputBlocks, hT', hq]
  have hnot : ¬ (P.length + t < t) := by omega
  simp [hnot]

/-- Decryption-verification accepts exactly the outputs of generation-encryption, and returns
their payload. -/
public theorem ccmDecrypt_eq_some_iff (ciph : Block → Block) (N : List UInt8)
    (hN : nonceLenOk N.length) (A C P : List UInt8) (t : Nat) (ht : macBytesOk t) :
    ccmDecrypt ciph N hN A C t ht = some P ↔ ∃ hq, ccmEncrypt ciph N hN A P hq t ht = C := by
  constructor
  · intro h
    have ht16 : t ≤ blockBytes := by simp [macBytesOk] at ht; simp only [blockBytes]; omega
    simp only [ccmDecrypt] at h
    split at h
    · cases h
    · rename_i hlen
      split at h
      · rename_i hc
        cases h
        have hX := length_xorOutputBlocks (fun j => ciph (ctrBlock N hN (j + 1)))
          (C.take (C.length - t))
        refine ⟨by rw [hX, List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]; exact hc.1, ?_⟩
        simp only [ccmEncrypt, xorOutputBlocks_xorOutputBlocks, ← hc.2]
        conv => rhs; rw [← List.take_append_drop (C.length - t) C]
        congr 1
        apply List.ext_getElem (by simp; omega)
        intro i _ _
        simp [UInt8.xor_assoc]
      · cases h
  · rintro ⟨hq, rfl⟩
    exact ccmDecrypt_ccmEncrypt ciph N hN A P t ht hq

/-- The ciphertext is `Plen + Tlen` bytes. -/
public theorem ccmEncrypt_length (ciph : Block → Block) (N : List UInt8) (hN : nonceLenOk N.length)
    (A P : List UInt8) (hq : payloadLenFitsQ (qOfNonceLen N.length) P.length = true) (t : Nat)
    (ht : macBytesOk t) : (ccmEncrypt ciph N hN A P hq t ht).length = P.length + t := by
  have ht : t ≤ blockBytes := by simp [macBytesOk] at ht; simp only [blockBytes]; omega
  simp only [ccmEncrypt, List.length_append, length_xorOutputBlocks, List.length_zipWith, macOf,
    List.length_take, Vector.length_toList]
  omega

/-! ## Examples

With the identity as cipher and a 13-byte zero nonce (`q = 2`). -/

open Spec.Block (vectorChunks)
open Spec.Endian (beFixedBytes)

-- A.2.2's three encodings of `a`.
example : encodeAadLen 0 = [] ∧ encodeAadLen 0xfeff = [0xfe, 0xff]
    ∧ encodeAadLen 0xff00 = [0xff, 0xfe, 0, 0, 0xff, 0]
    ∧ encodeAadLen (2 ^ 32) = [0xff, 0xff, 0, 0, 0, 1, 0, 0, 0, 0] := by
  decide +kernel

-- `B₀` for `t = 8`, `p = 3` and `a > 0` has the flags `0x40 + 8·3 + 1`, and `Ctr₁` has `q - 1`.
example : (formatB0 (List.replicate 13 0) (by decide) 8 3 1).toList
      = 0x59 :: List.replicate 13 0 ++ [0, 3]
    ∧ (ctrBlock (List.replicate 13 0) (by decide) 1).toList = 0x01 :: List.replicate 13 0 ++ [0, 1]
    := by
  decide +kernel

-- The empty payload, a `C` shorter than the MAC, and the limit `p < 2¹⁶`.
example :
    (ccmEncrypt id (List.replicate 13 0) (by decide) [] [] (by decide) 4 (by decide)).length = 4
    ∧ ccmDecrypt id (List.replicate 13 0) (by decide) []
        (ccmEncrypt id (List.replicate 13 0) (by decide) [] [] (by decide) 4 (by decide)) 4
        (by decide) = some []
    ∧ ccmDecrypt id (List.replicate 13 0) (by decide) [] [1, 2, 3] 4 (by decide) = none
    ∧ payloadLenFitsQ (qOfNonceLen 13) 65535 = true ∧ payloadLenFitsQ (qOfNonceLen 13) 65536 = false
    := by
  decide +kernel

-- A.1: no MAC of 0 or 5 bytes, no nonce of 6 or 14 bytes.
example : macBytesOk 0 = false ∧ macBytesOk 5 = false ∧ macBytesOk 16 = true
    ∧ nonceLenOk 6 = false ∧ nonceLenOk 14 = false ∧ nonceLenOk 7 = true := by
  decide

end Spec.Modes
