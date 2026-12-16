module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Cost
import RsaPss.Proofs.Machine.Tactic
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Machine.PriceSize
import all RsaPss.Proofs.Machine.PriceBase
import all RsaPss.Proofs.Machine.PriceTable
import all RsaPss.Proofs.Machine.PriceHash
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import IntegerEncodingTheorems
import all IntegerEncoding
import all RsaVerify
import all CeilDiv

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

variable {L n e y tr S : Nat}

theorem mul_sub_div_le (P n : Nat) : (P - 1) * (n / P - 1) ≤ n :=
  (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans (Nat.mul_div_le n P)

abbrev TR : List Nat := [3, 4, 43, 60, 78, 204, 282]

abbrev ibfC (L n tr : Nat) : Nat := 1130 * (cw L n tr * cw L n tr * cw L n tr)

set_option maxHeartbeats 4000000 in
theorem pc_ibf0A (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (BgA L n tr 0 S)
      (TR ++ [285, 286, 287, 288, 289, 290, 291]) TR (ibfC L n tr) (invertByFactor 279 285) := by
  have hW := cw_pow (L := L) (tr := tr) hn
  apply pc_fin
  case h =>
    simp only [Inverter.invertByFactor, block_cons₂, block_one]
    apply pc_seq (Ja := fun v => WInv L n e y v ∧ (v.1 285).toNat = n / (v.1 279).toNat)
    · refine pc_opG (C := 4 * (cw L n tr * cw L n tr)) (Or.inr (by decide)) (by decide) ?_ ?_
        (fun _ _ hB hx => hB.upd hx) (by pprod)
      · exact fun v h hb => (ob_div (J := WInv L n e y) (by decide) (by bnd)) v h hb
      · intro v h _
        refine ⟨h.upd (by decide) _, ?_⟩
        simp [upd, Op.eval, h.consts.hn]
    apply pc_seq (Ja := fun v => WInv L n e y v ∧ (v.1 285).toNat = n / (v.1 279).toNat ∧
      (v.1 286).toNat = (v.1 279).toNat - 1)
    · refine pc_opG (C := 16 * cw L n tr) (Or.inr (by decide)) (by decide) ?_ ?_
        (fun _ _ hB hx => hB.upd hx) (by plin)
      · exact fun v h hb => (ob_sub (J := fun v => WInv L n e y v ∧
          (v.1 285).toNat = n / (v.1 279).toNat) (by decide) (by bnd)) v h hb
      · intro v h _
        refine ⟨h.1.upd (by decide) _, ?_, ?_⟩
        · simpa [upd] using h.2
        · simp [upd, Op.eval, h.1.consts.h1]
    apply pc_seq (Ja := fun v => WInv L n e y v ∧ (v.1 286).toNat = (v.1 279).toNat - 1 ∧
      (v.1 287).toNat = n / (v.1 279).toNat - 1)
    · refine pc_opG (C := 16 * cw L n tr) (Or.inr (by decide)) (by decide) ?_ ?_
        (fun _ _ hB hx => hB.upd hx) (by plin)
      · exact fun v h hb => (ob_sub (J := fun v => WInv L n e y v ∧
          (v.1 285).toNat = n / (v.1 279).toNat ∧ (v.1 286).toNat = (v.1 279).toNat - 1)
          (by decide) (by bnd)) v h hb
      · intro v h _
        refine ⟨h.1.upd (by decide) _, ?_, ?_⟩
        · simpa [upd] using h.2.2
        · simp [upd, Op.eval, h.1.consts.h1, h.2.1]
    apply pc_seq (Ja := WInv L n e y)
    · refine pc_opG (C := 4 * (cw L n tr * cw L n tr)) (Or.inr (by decide)) (by decide) ?_ ?_
        (fun _ _ hB hx => hB.upd hx) (by pprod)
      · intro v h _
        simp only [List.map, Op.eval, bsize, h.2.1, h.2.2]
        bg_simp
        exact bits_mono (mul_sub_div_le _ _)
      · exact fun v h _ => h.1.upd (by decide) _
    repeat pstep
  case hC => simp only [ibfC]; omega
  case hT => decide

set_option maxHeartbeats 4000000 in
theorem pc_ibf0B (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (BgB L n tr 0 S)
      (TR ++ [290, 291, 292, 293, 294, 295, 296]) TR (ibfC L n tr) (invertByFactor 261 290) := by
  have hW := cw_pow (L := L) (tr := tr) hn
  apply pc_fin
  case h =>
    simp only [Inverter.invertByFactor, block_cons₂, block_one]
    apply pc_seq (Ja := fun v => WInv L n e y v ∧ (v.1 290).toNat = n / (v.1 261).toNat)
    · refine pc_opG (C := 4 * (cw L n tr * cw L n tr)) (Or.inr (by decide)) (by decide) ?_ ?_
        (fun _ _ hB hx => hB.upd hx) (by pprod)
      · exact fun v h hb => (ob_div (J := WInv L n e y) (by decide) (by bnd)) v h hb
      · intro v h _
        refine ⟨h.upd (by decide) _, ?_⟩
        simp [upd, Op.eval, h.consts.hn]
    apply pc_seq (Ja := fun v => WInv L n e y v ∧ (v.1 290).toNat = n / (v.1 261).toNat ∧
      (v.1 291).toNat = (v.1 261).toNat - 1)
    · refine pc_opG (C := 16 * cw L n tr) (Or.inr (by decide)) (by decide) ?_ ?_
        (fun _ _ hB hx => hB.upd hx) (by plin)
      · exact fun v h hb => (ob_sub (J := fun v => WInv L n e y v ∧
          (v.1 290).toNat = n / (v.1 261).toNat) (by decide) (by bnd)) v h hb
      · intro v h _
        refine ⟨h.1.upd (by decide) _, ?_, ?_⟩
        · simpa [upd] using h.2
        · simp [upd, Op.eval, h.1.consts.h1]
    apply pc_seq (Ja := fun v => WInv L n e y v ∧ (v.1 291).toNat = (v.1 261).toNat - 1 ∧
      (v.1 292).toNat = n / (v.1 261).toNat - 1)
    · refine pc_opG (C := 16 * cw L n tr) (Or.inr (by decide)) (by decide) ?_ ?_
        (fun _ _ hB hx => hB.upd hx) (by plin)
      · exact fun v h hb => (ob_sub (J := fun v => WInv L n e y v ∧
          (v.1 290).toNat = n / (v.1 261).toNat ∧ (v.1 291).toNat = (v.1 261).toNat - 1)
          (by decide) (by bnd)) v h hb
      · intro v h _
        refine ⟨h.1.upd (by decide) _, ?_, ?_⟩
        · simpa [upd] using h.2.2
        · simp [upd, Op.eval, h.1.consts.h1, h.2.1]
    apply pc_seq (Ja := WInv L n e y)
    · refine pc_opG (C := 4 * (cw L n tr * cw L n tr)) (Or.inr (by decide)) (by decide) ?_ ?_
        (fun _ _ hB hx => hB.upd hx) (by pprod)
      · intro v h _
        simp only [List.map, Op.eval, bsize, h.2.1, h.2.2]
        bg_simp
        exact bits_mono (mul_sub_div_le _ _)
      · exact fun v h _ => h.1.upd (by decide) _
    repeat pstep
  case hC => simp only [ibfC]; omega
  case hT => decide

theorem pc_ibfA (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (BgV L n tr S) TR TR (ibfC L n tr)
      (invertByFactor 279 285) := by
  refine pc_tab (B' := BgA L n tr 0 S) (pc_ibf0A (L := L) (e := e) (y := y) (tr := tr) hn) ?_ ?_
  · intro r hr
    simp only [TR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    refine ⟨by simp only [TR, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hr.1, ?_⟩
    obtain ⟨-, h0, h1, h2, h3, h4, h5, h6⟩ := hr
    simp only [BgA, h0, h1, h2, h3, h4, h5, h6, if_false, le_refl]
  · intro r hr
    refine ⟨hr, ?_⟩
    by_cases h : r ∈ [285, 286, 287, 288, 289, 290, 291]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bg_simp <;>
        bnd
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      simp only [BgA, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        if_false, le_refl]

theorem pc_ibfB (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) TR TR (ibfC L n tr)
      (invertByFactor 261 290) := by
  refine pc_tab (B' := BgB L n tr 0 S) (pc_ibf0B (L := L) (e := e) (y := y) (tr := tr) hn) ?_ ?_
  · intro r hr
    simp only [TR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    refine ⟨by simp only [TR, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hr.1, ?_⟩
    obtain ⟨-, h0, h1, h2, h3, h4, h5, h6⟩ := hr
    simp only [BgB, h0, h1, h2, h3, h4, h5, h6, if_false, le_refl]
  · intro r hr
    refine ⟨hr, ?_⟩
    by_cases h : r ∈ [290, 291, 292, 293, 294, 295, 296]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bg_simp <;>
        bnd
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      simp only [BgB, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        if_false, le_refl]

abbrev bigC (L n tr : Nat) : Nat :=
  ibfC L n tr + 750 * (cw L n tr * cw L n tr * cw L n tr)

def bigS : Stmt := block [
        .op 263 .os2ip [201], .op 264 .powMod [263, rE, rN],
        .op 265 .i2osp [264, cK], .lookup 266 1 265, .op 267 .eq [266, c0],
        .ite 267 (.op rRes .add [c0, c0]) (block [
          .op 268 .os2ip [266],
          .op 279 .gcd [268, rN], .op 280 .eq [279, c1],
          .ite 280
            (block [.op 281 .modInv [268, rN], .op 282 .mul [263, 281], .op rRes .mod [282, rN]])
            (invertByFactor 279 285)])]

set_option maxHeartbeats 4000000 in
theorem pc_big (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (BgV L n tr S) (TR ++ [263]) TR (bigC L n tr)
      bigS := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have hA := pc_ibfA (L := L) (e := e) (y := y) (tr := tr) (S := S) hn
  have h280 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (BgV L n tr S) TR TR
      (420 * (cw L n tr * cw L n tr * cw L n tr))
      (block [.op 281 .modInv [268, rN], .op 282 .mul [263, 281], .op rRes .mod [282, rN]]) := by
    apply pc_fin
    case h =>
      simp only [block_cons₂, block_one]
      repeat pstep
    case hC => omega
    case hT => decide
  have hadd : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (BgV L n tr S) TR TR
      (16 * cw L n tr) (.op rRes .add [c0, c0]) := by pstep
  apply pc_fin
  case h =>
    simp only [bigS, block_cons₂, block_one]
    iterate 5 pstep
    apply pc_iteM hadd
    iterate 3 pstep
    exact pc_iteM h280 hA
  case hC => simp only [bigC, ibfC]; omega
  case hT => decide

def R203 (n : Nat) (v : View) : Prop :=
  ∃ l, v.1 201 = .bytes l ∧ (v.1 203 = .num 0 → l.length ≤ modulusLength n)

theorem R203_frame : ∀ v w : View, (∀ r ∈ [201, 203], w.1 r = v.1 r) → R203 n v → R203 n w :=
  fun v w h hv => by
    obtain ⟨l, h1, h2⟩ := hv
    exact ⟨l, (h 201 (by simp)).trans h1, fun h3 => h2 ((h 203 (by simp)).symm.trans h3)⟩

theorem bndV_in (v : View) (h : (WInv L n e y v ∧ R203 n v) ∧ v.1 203 = .num 0)
    (hB : BndX (Bg L n tr 0 S) TR v) : BndX (BgV L n tr S) (TR ++ [263]) v := by
  intro r hr
  have hrTR : r ∉ TR := fun hm => hr (List.mem_append_left _ hm)
  have h263 : r ≠ 263 := fun e => hr (by simp [e])
  have h204 : r ≠ 204 := fun e => hrTR (by simp [e])
  have h282 : r ≠ 282 := fun e => hrTR (by simp [e])
  have hb := hB r hrTR
  by_cases h201 : r = 201
  · subst h201
    obtain ⟨l, hl, hk⟩ := h.1.2
    have hk' := hk h.2
    have hb' : bsize (v.1 201) ≤ 8 * S := by simpa [Bg] using hb
    simp only [hl, bsize] at hb' ⊢
    simp only [BgV, BgW, if_true, ↓reduceIte, Nat.reduceEqDiff]; omega
  · simp only [BgV, BgW, h201, h204, h263, h282, if_false]; exact hb

theorem BgV_le (r : Nat) : BgV L n tr S r ≤ Bg L n tr 0 S r := by
  simp only [BgV, BgW]; split_ifs <;> subst_vars <;> simp [Bg] <;> omega

abbrev resultC (L n tr : Nat) : Nat := bigC L n tr + 600 * (cw L n tr * cw L n tr * cw L n tr)

set_option maxHeartbeats 4000000 in
theorem pc_result (hn : 0 < n) :
    PC (KT L n e tr) (fun v => WInv L n e y v ∧ R203 n v) (WInv L n e y) (Bg L n tr 0 S) TR TR
      (resultC L n tr) result := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have hB := pc_ibfB (L := L) (e := e) (y := y) (tr := tr) (S := S) hn
  have hbig := pc_big (L := L) (e := e) (y := y) (tr := tr) (S := S) hn
  have hbig' : PC (KT L n e tr) (fun v => (WInv L n e y v ∧ R203 n v) ∧ v.1 203 = .num 0)
      (WInv L n e y) (Bg L n tr 0 S) TR TR (bigC L n tr) bigS :=
    pc_tabX (pc_pre hbig (fun v h => h.1.1) (fun _ h => h)) (fun v h hb => bndV_in v h hb)
      (fun r _ => Or.inl ⟨by assumption, BgV_le r⟩)
  have hadd : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) TR TR
      (16 * cw L n tr) (.op rRes .add [c0, c0]) := by pstep
  have hadd' : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R203 n v) (WInv L n e y)
      (Bg L n tr 0 S) TR TR (16 * cw L n tr) (.op rRes .add [c0, c0]) :=
    pc_pre hadd (fun v h => h.1) (fun _ h => h)
  have h203 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R203 n v) (WInv L n e y)
      (Bg L n tr 0 S) TR (TR ++ TR) (max (16 * cw L n tr) (bigC L n tr) + 1)
      (.ite 203 (.op rRes .add [c0, c0]) bigS) :=
    pc_iteR hadd' hbig'
  have hfr : ∀ {st : Stmt} {C : Nat}, (∀ r ∈ [201, 203], r ∉ writes st) →
      PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) TR TR C st →
      PC (KT L n e tr) (fun v => WInv L n e y v ∧ R203 n v) (fun v => WInv L n e y v ∧ R203 n v)
        (Bg L n tr 0 S) TR TR C st :=
    fun hw h => pc_frame [201, 203] (R203 n) R203_frame hw h
  have s260 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) TR TR
      (16 * cw L n tr) (.op 260 .eq [rY, c0]) := by pstep
  have s261 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) TR TR
      (512 * (cw L n tr * cw L n tr * cw L n tr)) (.op 261 .gcd [rY, rN]) := by pstep
  have s262 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) TR TR
      (16 * cw L n tr) (.op 262 .eq [261, c1]) := by pstep
  apply pc_fin
  case h =>
    simp only [Inverter.result, block_cons₂, block_one]
    apply pc_seq (hfr (by decide) s260)
    apply pc_iteM hadd'
    apply pc_seq (hfr (by decide) s261)
    apply pc_seq (hfr (by decide) s262)
    have hX := pc_post (T' := TR) h203 (fun _ h => h) (by decide)
    have hY : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R203 n v) (WInv L n e y)
        (Bg L n tr 0 S) TR TR (ibfC L n tr) (invertByFactor 261 290) :=
      pc_pre hB (fun v h => h.1) (fun _ h => h)
    exact pc_iteM hX hY
  case hC => simp only [resultC, bigC, ibfC]; omega
  case hT => decide

end RsaPss.Proofs.Mach
