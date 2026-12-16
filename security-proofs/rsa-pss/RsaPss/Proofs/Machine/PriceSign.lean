module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Cost
import RsaPss.Proofs.Machine.Tactic
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Machine.PriceSize
import all RsaPss.Proofs.Machine.PriceBase
import all RsaPss.Proofs.Machine.PriceTable
import all RsaPss.Proofs.Machine.PriceHash
import all RsaPss.Proofs.Machine.Forger
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import IntegerEncodingTheorems
import all IntegerEncoding
import all RsaVerify
import all CeilDiv

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

variable {L n e y tr Q S : Nat} {T : List Nat}

set_option maxHeartbeats 2000000 in
theorem pc_program142 (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [43, 60, 78] [43, 60, 78]
      (700 * cw L n tr) (Inverter.program 142 130 150) := by
  apply pc_fin
  case h =>
    simp only [Inverter.program, block_cons₂, block_one]
    repeat pstep
  case hC => omega
  case hT => decide

set_option hygiene false in
macro "pstepSg" : tactic => `(tactic| first
  | ((with_reducible apply pc_seq); (· first
      | ((with_reducible refine pc_hash hn); done)))
  | ((with_reducible apply pc_seqJ); (· first
      | ((with_reducible refine pc_sampleRep hn (Or.inr ⟨rfl, rfl⟩) ?_); decide)
      | ((with_reducible refine pc_insertBlocks hn (Or.inr ⟨rfl, rfl, rfl⟩) ?_); decide)
      | ((with_reducible refine pc_program142 hn); done)))
  | pstep)

def signC (L n tr Q : Nat) : Nat :=
  2 * (mgfBlocks L n * ibC L n tr) + 3000 * cw L n tr + 17 * Q + 8

set_option maxHeartbeats 4000000 in
theorem pc_sign (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [4, 43, 60, 78] [43, 60, 78]
      (signC L n tr Q) Inverter.sign := by
  have hW := cw_pow (L := L) (tr := tr) hn
  apply pc_fin
  case h =>
    simp only [Inverter.sign, Inverter.signEmbed, block_cons₂, block_one, copy]
    repeat pstepSg
  case hC => simp only [signC, hashC]; omega
  case hT => decide

theorem Bg_eq_of {Q S : Nat} {r : Nat} (h : r ∉ [3, 43, 60, 78]) :
    Bg L n tr Q S r = Bg L n tr 0 S r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h3, h43, h60, h78⟩ := h
  simp only [Bg, h3, h43, h60, h78, if_false]

theorem hbound_sign (hn : 0 < n) :
    HBound (PInv L n e y tr) (KT L n e tr) 55 Inverter.sign
      (8192 * (mgfBlocks L n + 1) * cw L n tr) := by
  intro v X hv q hq
  have hW := cw_pow (L := L) (tr := tr) hn
  have hB : BndX (Bg L n tr X.length 0) [4, 43, 60, 78] (upd v 3 (.bytes X)) := by
    intro r hr
    by_cases h3 : r = 3
    · subst h3; simp only [Mach.upd, Function.update_self, bsize, Bg, if_true]; omega
    · simp only [Mach.upd, Function.update_of_ne h3]
      have hr' : r ∉ [3, 43, 60, 78] := by simp_all
      rw [Bg_eq_of hr']
      exact hv.2 r (by simp_all)
  have H := pc_sign (L := L) (e := e) (y := y) (tr := tr) (Q := X.length) (S := 0) hn
    (upd v 3 (.bytes X)) (hv.1.upd (by decide) _) hB q hq
  obtain ⟨hc, hW', hB'⟩ := H
  have h4 : (q.1.1 4).size ≤ cw L n tr := by
    have := hB' 4 (by decide)
    rw [bg_4] at this
    rw [size_eq_bsize]
    simp only [cw, modulusLength, Spec.ceilDiv] at this ⊢
    omega
  refine ⟨⟨hW', fun r hr => ?_⟩, ?_⟩
  · have hr' : r ∉ [3, 43, 60, 78] := by simp_all
    rw [← Bg_eq_of hr']
    exact hB' r (by simp_all)
  · have ht : triesOf (upd v 3 (.bytes X)) = triesV v := tries_upd (by decide) _
    simp only [triesOf] at ht hc
    simp only [triesV, signC, ibC] at ht hc ⊢
    rw [ht] at hc
    generalize cw L n tr = W at *
    generalize mgfBlocks L n = N at *
    have e1 : 8192 * (N + 1) * W = 8192 * (N * W) + 8192 * W := by ring
    have e2 : N * (240 * W) = 240 * (N * W) := by ring
    rw [e1]
    rw [e2] at hc
    omega

end RsaPss.Proofs.Mach
