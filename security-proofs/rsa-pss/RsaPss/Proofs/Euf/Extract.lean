module

import all RsaPss.Proofs.Euf.SignStep
import all RsaPss.Proofs.Euf.Root
import all RsaVerify
import IntegerEncodingTheorems

open OracleSpec OracleComp
open scoped ENNReal
open Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Euf

open Reduction

variable {L : ℕ}

theorem embeddedAt_of_mem {T : Table L} {X : List UInt8} {h : Vector UInt8 L} {x y : ℕ}
    (hm : (X, h, some (x, y)) ∈ T) :
    ∃ x' X' h', embeddedAt T y = some x' ∧ (X', h', some (x', y)) ∈ T := by
  cases hE : embeddedAt T y with
  | none =>
    unfold embeddedAt at hE
    rw [List.findSome?_eq_none_iff] at hE
    have := hE _ hm
    simp at this
  | some x' =>
    unfold embeddedAt at hE
    obtain ⟨⟨X', h', t⟩, hm', ht⟩ := List.exists_of_findSome?_eq_some hE
    cases t with
    | some pair =>
      obtain ⟨x'', y''⟩ := pair
      simp only at ht
      split at ht
      · rename_i hy
        simp only [Option.some.injEq] at ht
        subst ht; subst hy
        exact ⟨_, X', h', rfl, hm'⟩
      · cases ht
    | none => simp at ht

theorem isMPrime_mPrime' (mH : Vector UInt8 L) (salt : List UInt8) (hs : salt.length = L) :
    isMPrime L (List.replicate 8 0 ++ mH.toList ++ salt) = true := by
  unfold isMPrime
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, Vector.length_toList, hs]; omega
  · rw [List.append_assoc, List.take_left' (by simp)]

theorem drop_mPrime' (mH : Vector UInt8 L) (salt : List UInt8) :
    (List.replicate 8 (0 : UInt8) ++ mH.toList ++ salt).drop (L + 8) = salt := by
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
    List.length_replicate, show L + 8 - 8 = L by omega, List.drop_left' (by simp)]

theorem rsavp1_some {n e s m : ℕ} (h : rsavp1 n e s = some m) : s < n ∧ m = Nat.powMod s e n := by
  unfold rsavp1 at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h; exact ⟨hc.2, rfl⟩
  · cases h

section Extract

variable {n e yStar : ℕ} (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n)
  (hsize : bits n ≤ 16384)

include hL hbits hsize in
theorem extract_eq {p q d x₀ : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hnpq : n = p * q) (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) (hx₀ : x₀ < n)
    (hyStar : Nat.powMod x₀ e n = yStar)
    {s : St L} {T : Table L} (hR : TabRel n e yStar s T) (M S : List UInt8)
    (hv : ∀ f : List UInt8 → Vector UInt8 L, (∀ X u, s.cache X = some u → f X = u) →
      pssVerifyWith (m := Id) f n e M S L = true)
    {mH : Vector UInt8 L} (hM : s.cache M = some mH) (hwin : M ∉ s.log.map Prod.fst)
    (hncoll : ¬ ∃ q ∈ s.log, q.1 ≠ M ∧ q.2 = mH) :
    extract n e yStar S T = x₀ := by
  classical
  set H₀ : List UInt8 :=
    (((I2OSP(Nat.powMod (os2ip S) e n, emLen n)).getD []).drop (maskLen L n)).take L
  set w : Vector UInt8 L := if (Vector.replicate L (0 : UInt8)).toList = H₀ then
    Vector.replicate L 1 else Vector.replicate L 0
  have hw : w.toList ≠ H₀ := by
    simp only [w]
    split
    · rename_i h; rw [← h]; intro h'
      have := congrArg (fun l => l.head?) h'
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      simp [List.replicate_succ] at this
    · assumption
  set f : List UInt8 → Vector UInt8 L := fun X => (s.cache X).getD w
  have hf : ∀ X u, s.cache X = some u → f X = u := fun X u h => by simp [f, h]
  have hacc := hv f hf
  have hfM : f M = mH := hf M mH hM
  unfold pssVerifyWith at hacc
  simp only at hacc
  split at hacc
  · cases hacc
  rename_i hlen
  cases hr : rsavp1 n e (os2ip S) with
  | none => rw [hr] at hacc; cases hacc
  | some mRep =>
  rw [hr] at hacc
  obtain ⟨hsn, hmRep⟩ := rsavp1_some hr
  simp only at hacc
  cases hI : I2OSP(mRep, Spec.ceilDiv (bits n - 1) 8) with
  | none => rw [hI] at hacc; cases hacc
  | some EM =>
  rw [hI] at hacc
  simp only at hacc
  have hEM : (I2OSP(Nat.powMod (os2ip S) e n, emLen n)).getD [] = EM := by
    rw [← hmRep]; show (I2OSP(mRep, Spec.ceilDiv (bits n - 1) 8)).getD [] = EM; rw [hI]; rfl
  have hosEM : os2ip EM = mRep := os2ip_i2osp hI
  obtain ⟨salt, hsalt, hH, huniq⟩ := Program.unique hL hbits hsize f M EM hacc
  rw [hfM] at hH
  set M'' := List.replicate 8 (0 : UInt8) ++ mH.toList ++ salt
  have hH₀ : (EM.drop (maskLen L n)).take L = H₀ := by simp only [H₀, hEM]
  obtain ⟨h'', hc''⟩ : ∃ h'', s.cache M'' = some h'' := by
    cases hc : s.cache M'' with
    | some h'' => exact ⟨h'', rfl⟩
    | none =>
      exfalso; apply hw
      have : f M'' = w := by simp [f, hc]
      rw [← hH₀, ← hH, this]
  have hfM'' : f M'' = h'' := hf _ _ hc''
  obtain ⟨tag, htag⟩ := mem_of_lookup ((hR.cache M'').symm.trans hc'')
  cases tag with
  | some pair =>
    obtain ⟨x, y⟩ := pair
    obtain ⟨hx, hyv, hyrep, u, hu1, hu2⟩ := hR.emb _ _ _ _ htag
    rw [drop_mPrime'] at hu1 hu2
    have hEMy := huniq y u hyv (by rw [hu1, ← hfM'', hH])
      (fun b hb => hf _ _ ((hR.cache b.1).trans (hu2 b hb)))
    have hmy : mRep = y := by
      rw [← hosEM, hEMy]
      exact Program.os2ip_pEM hL hbits hyv
    obtain ⟨x', X', h', hE, hm'⟩ := embeddedAt_of_mem htag
    obtain ⟨hx', -, hy', -⟩ := hR.emb _ _ _ _ hm'
    unfold extract
    rw [if_neg hlen]
    simp only
    rw [← hmRep, hmy, hE]
    simp only
    subst hnpq
    refine extract_arith hp hq hpq hed hx₀ hyStar hx' hy' ?_ hsn (by rw [← hmRep, hmy])
    intro h0
    simp [Program.validRep_iff, h0] at hyv
  | none =>
    obtain ⟨q', hq', salt₀, hX⟩ := hR.signed _ _ htag (isMPrime_mPrime' mH salt hsalt)
    simp only [M'', mPrime, List.append_assoc, List.append_cancel_left_eq] at hX
    have hmq : mH = q'.2 := by
      have := List.append_inj hX (by simp)
      exact Vector.toList_inj.1 this.1
    by_cases hqM : q'.1 = M
    · exact absurd (List.mem_map.2 ⟨q', hq', hqM⟩) hwin
    · exact absurd ⟨q', hq', hqM, hmq.symm⟩ hncoll

end Extract

end RsaPss.Proofs.Euf
