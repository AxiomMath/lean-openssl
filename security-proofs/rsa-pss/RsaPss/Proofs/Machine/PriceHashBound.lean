module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Cost
import RsaPss.Proofs.Machine.Tactic
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Machine.PriceSize
import all RsaPss.Proofs.Machine.PriceBase
import all RsaPss.Proofs.Machine.PriceTable
import all RsaPss.Proofs.Machine.PriceHash
import all RsaPss.Proofs.Machine.PriceSign
import all RsaPss.Proofs.Machine.Forger
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

variable {L n e y tr : Nat}

theorem hbound_hash (hn : 0 < n) :
    HBound (PInv L n e y tr) (KT L n e tr) 55 Inverter.hash
      (4096 * (mgfBlocks L n + 1) * cw L n tr) := by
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
  have H := pc_hash (L := L) (e := e) (y := y) (tr := tr) (Q := X.length) (S := 0) hn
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
    simp only [triesV, hashC, ibC] at ht hc ⊢
    rw [ht] at hc
    generalize cw L n tr = W at *
    generalize mgfBlocks L n = N at *
    have e1 : 4096 * (N + 1) * W = 4096 * (N * W) + 4096 * W := by ring
    have e2 : N * (240 * W) = 240 * (N * W) := by ring
    rw [e1]
    rw [e2] at hc
    omega

end RsaPss.Proofs.Mach
