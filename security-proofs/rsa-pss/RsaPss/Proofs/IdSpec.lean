module

import RsaPss.Signer
import all RsaPss.Proofs.Reduction
import all RsaVerify
import all RsaVerifyTheorems
import all Block
import Mathlib.Tactic.SplitIfs

namespace RsaPss.Proofs

open Spec.Modarith Spec.RsaVerify

def hashFn {L : Nat} (hL : 0 < L) (f : List UInt8 → Vector UInt8 L) : Spec.HashFunction where
  B := L
  L := L
  hash := f
  L_pos := hL
  L_le_B := Nat.le_refl L

private theorem clearLeftmostBits_eq (u : Nat) (l : List UInt8) :
    RsaPss.clearLeftmostBits u l = Spec.RsaVerify.clearLeftmostBits u l := by
  cases l <;> rfl

variable {L : Nat} (hL : 0 < L) (f : List UInt8 → Vector UInt8 L)

theorem mapM_run_id (seed : List UInt8) (l : List Nat) :
    (List.mapM (m := OptionT Id) (fun counter => do
        let C ← OptionT.mk (pure (i2osp counter 4))
        let H ← (OptionT.lift (f (seed ++ C) : Id (Vector UInt8 L)) : OptionT Id (Vector UInt8 L))
        pure H.toList) l).run =
      List.mapM (fun counter => do
        let C ← i2osp counter 4
        pure (f (seed ++ C)).toList) l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.mapM_cons, OptionT.run_bind, OptionT.run_mk, OptionT.run_lift, OptionT.run_pure,
      Option.elimM]
    rcases i2osp c 4 with _ | C
    · rfl
    · rw [← ih]
      generalize OptionT.run (List.mapM (m := OptionT Id) _ l) = T
      cases T <;> rfl

theorem mgf1With_id (seed : List UInt8) (len : Nat) :
    (mgf1With (m := Id) f seed len).run = mgf1 (hashFn hL f) seed len := by
  unfold mgf1With mgf1
  by_cases h : 2 ^ 32 * L < len
  · simp only [hashFn, h, ↓reduceIte]; rfl
  · simp only [hashFn, h, ↓reduceIte, OptionT.run_bind, mapM_run_id]
    generalize List.mapM (m := Option) _ _ = T
    cases T <;> rfl

theorem emsaPssEncodeWith_id (salt M : List UInt8) (emBits : Nat) :
    emsaPssEncodeWith (m := Id) f salt M emBits = emsaPssEncode (hashFn hL f) M emBits salt := by
  unfold emsaPssEncodeWith emsaPssEncode
  dsimp only
  by_cases hc : Spec.ceilDiv emBits 8 < L + salt.length + 2
  · simp only [hashFn, hc, ↓reduceIte, ↓reduceDIte]; rfl
  · simp only [hc, ↓reduceIte]
    have := mgf1With_id hL f
    simp only [hashFn] at this
    simp only [this]
    simp only [show ¬ Spec.ceilDiv emBits 8 < (hashFn hL f).L + salt.length + 2 from hc,
      ↓reduceDIte]
    split
    · rename_i hm
      simp only [hashFn] at hm
      dsimp only [bind]
      rw [hm]; rfl
    · rename_i dbMask hm
      simp only [hashFn] at hm
      dsimp only [bind]
      rw [hm]
      simp only [clearLeftmostBits_eq, Spec.Block.xorBytes]
      rfl

theorem emsaPssVerifyWith_id (M EM : List UInt8) (emBits sLen : Nat) :
    emsaPssVerifyWith (m := Id) f M EM emBits sLen = emsaPssVerify (hashFn hL f) M EM emBits sLen := by
  have := mgf1With_id hL f
  simp only [hashFn] at this
  unfold emsaPssVerifyWith emsaPssVerify
  dsimp only [bind, pure, hashFn]
  simp only [this, clearLeftmostBits_eq]
  rfl

theorem pssVerifyWith_id (n e : Nat) (M S : List UInt8) (sLen : Nat) :
    pssVerifyWith (m := Id) f n e M S sLen = pssVerify (hashFn hL f) n e M S sLen := by
  unfold pssVerifyWith pssVerify
  simp only [emsaPssVerifyWith_id hL f]
  rfl

end RsaPss.Proofs
