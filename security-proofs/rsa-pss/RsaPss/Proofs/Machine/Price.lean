module

public import RsaPss.Proofs.PM
public import RsaPss.Proofs.Inverter
public import RsaPss.Proofs.Reduction
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import all RsaPss.Proofs.Reduction
import all RsaPss.Proofs.Machine.Forger
import all RsaPss.Proofs.Machine.PriceTable
import all RsaPss.Proofs.Machine.PriceHash
import all RsaPss.Proofs.Machine.PriceHashBound
import all RsaPss.Proofs.Machine.PriceSign
import all RsaPss.Proofs.Machine.PriceSetup
import all RsaPss.Proofs.Machine.PriceFinish

open OracleSpec OracleComp Spec.Notation Spec.Modarith

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

def costW (L n tr : Nat) : Nat := ⌈bits n / 8⌉ + L + ⌈bits tr / 8⌉ + 8

def tryPriceBits (n e W : Nat) : Nat :=
  max 1 (MulPow.popc e + (bits e - 1)) * MulPow.mulModPrice ⌈bits n / 8⌉ ⌈bits n / 8⌉ +
    bits e * (4 * ⌈bits n / 8⌉ + 9) + 64 * W

theorem tryPriceBits_eq (L n e tr : Nat) : tryPriceBits n e (costW L n tr) = KT L n e tr := rfl

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
theorem run_cost_bits {L n e y : Nat} (_hL : 0 < L) (hn : 0 < n) (he : e < n) (hy : y < n)
    (qS qH : Nat) (adv : Forger L)
    (hQ : (adv ⟨n, e⟩).IsQueryBoundP (·.isRight) qS ∧
      (adv ⟨n, e⟩).IsQueryBoundP (fun q => q.elim Sum.isRight (fun _ => false)) qH) :
    let W := costW L n (tries L qS qH)
    ∀ out ∈ support (PM.run L (prog L qS qH) adv ⟨n, e⟩ y),
      out.2.cost ≤ tries L qS qH * tryPriceBits n e W +
        2 ^ 13 * (qH + 2 * qS + 1) * (mgfBlocks L n + 1) * W + 2 ^ 12 * W ^ 3 + 56 * out.2.io := by
  intro W out hout
  show out.2.cost ≤ tries L qS qH * KT L n e (tries L qS qH) +
    2 ^ 13 * (qH + 2 * qS + 1) * (mgfBlocks L n + 1) * cw L n (tries L qS qH) +
      2 ^ 12 * cw L n (tries L qS qH) ^ 3 + 56 * out.2.io
  have e1 : (prog L qS qH).setup = setup L (tries L qS qH) := rfl
  have e2 : (prog L qS qH).hash = Inverter.hash := rfl
  have e3 : (prog L qS qH).sign = Inverter.sign := rfl
  have e4 : (prog L qS qH).finish = finish := rfl
  have hSet := setup_hSet (L := L) hn he hy (tries L qS qH)
  have hH := hbound_hash (L := L) (e := e) (y := y) (tr := tries L qS qH) hn
  have hS := hbound_sign (L := L) (e := e) (y := y) (tr := tries L qS qH) hn
  have hF := finish_hF (L := L) (e := e) (y := y) (tr := tries L qS qH) hn
  generalize prog L qS qH = Pg at hout e1 e2 e3 e4
  rw [← e1] at hSet
  rw [← e2] at hH
  rw [← e3] at hS
  rw [← e4] at hF
  have H := run_cost_of (I := PInv L n e y (tries L qS qH)) (K := KT L n e (tries L qS qH))
    (W := cw L n (tries L qS qH)) (cX := 55) Pg adv hQ hSet hH hS hF
    (fun v hv => ?_) ?_ (fun v hv => ⟨hv.1.consts.hn, hv.1.consts.he⟩) out hout
  · have hW := (cw_pow (L := L) (tr := tries L qS qH) hn).1
    clear hSet hH hS hF hout e1 e2 e3 e4 hQ
    generalize mgfBlocks L n = N at *
    generalize cw L n (tries L qS qH) = V at *
    generalize KT L n e (tries L qS qH) = K at *
    generalize tries L qS qH = t at *
    have h3 : V ^ 3 = V * V * V := by ring
    rw [h3] at H ⊢
    have h4 : V ≤ (N + 1) * V := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    nlinarith [h4]
  · rw [hv.1.consts.hn, hv.1.consts.he]
    have := bits_mono he.le
    simp only [Val.size, cw, Spec.ceilDiv]
    omega
  · have := bits_mono he.le
    have := bits_mono hy.le
    simp only [Val.size, cw, Spec.ceilDiv]
    omega

end RsaPss.Proofs.Mach
