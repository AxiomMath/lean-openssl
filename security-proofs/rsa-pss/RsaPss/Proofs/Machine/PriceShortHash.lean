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

variable {L n e y tr Q S : Nat}

theorem length_toBytes_le_size (x : Val) : x.toBytes.length ≤ x.size := by
  cases x <;> simp [Val.toBytes, Val.size]

set_option hygiene false in
macro "jtr" : tactic => `(tactic| first
  | exact fun v x h => ⟨WInv.upd h.1 (by decide) x, hR _ _ _ (by decide) h.2.1,
      by simpa [Mach.upd, Function.update_apply] using h.2.2⟩
  | exact fun v x h => ⟨WInv.upd h.1 (by decide) x, hR _ _ _ (by decide) h.2⟩)

set_option hygiene false in
macro "pstepR" : tactic => `(tactic| first
  | ((with_reducible refine pc_op (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jtr | plin | ob)
  | ((with_reducible refine pc_op (C := 4 * (cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jtr | pprod | ob)
  | ((with_reducible refine pc_opE (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jtr | plin | ob)
  | ((with_reducible refine pc_lookup (C := 48 * cw L n tr) ?_ ?_ ?_ ?_ (ob_lookup0 (L := L) (n := n) (e := e) (y := y) ?_ ?_) ?_) <;>
      first | nt | jtr | wj | bnd)
  | ((with_reducible refine pc_sampleBytes (C := 64 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | jtr | cv | bnd))

set_option maxHeartbeats 2000000 in
theorem pc_hashShort0 (hn : 0 < n) (R : View → Prop)
    (hR : ∀ v d x, (40 ≤ d ∧ d < 100 ∨ d = 4) → R v → R (upd v d x))
    (hRi : ∀ v k x, R v → R (ins v 0 k x)) :
    PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rIn).size ≤ L + 4)
      (fun v => WInv L n e y v ∧ R v ∧ (v.1 rOut).size ≤ L)
      (Bg L n tr 0 S) [4, 43, 60, 78] [43, 60, 78] (400 * cw L n tr) Inverter.hash := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have f1 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v) (fun v => WInv L n e y v ∧ R v) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) ([4, 43, 60, 78].erase 43) (64 * cw L n tr)
      (.sampleBytes 66 cL) := by pstepR
  have f2 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v) (fun v => WInv L n e y v ∧ R v) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) ([4, 43, 60, 78].erase 43) (16 * cw L n tr)
      (.op 67 .append [66, cByte0]) := by pstepR
  have f3 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v) (fun v => WInv L n e y v ∧ R v) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) ([4, 43, 60, 78].erase 43) (96 * cw L n tr)
      (.insert 0 rIn 67) := by
    refine pc_insert (C := 96 * cw L n tr) (by decide) (by decide) ?_ (by bnd)
    intro v h hb
    exact ⟨(ins0_inv (by decide) (by bnd)) v h.1 hb, hRi _ _ _ h.2⟩
  have f4 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rOut).size ≤ L) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) (([4, 43, 60, 78].erase 43).erase 4) (16 * cw L n tr)
      (.op rOut .append [66, cEmpty]) := by
    refine pc_opG (C := 16 * cw L n tr) (Or.inr (by decide)) (by decide) (by ob) ?_
      (fun _ _ hB hx => hB.upd hx) (by plin)
    intro v h hb
    refine ⟨h.1.upd (by decide) _, hR _ _ _ (by decide) h.2, ?_⟩
    have := hb.len (r := 66) (by decide)
    simp only [Mach.upd, Function.update_self, List.map, Op.eval, h.1.consts.hEmpty, cEmpty,
      toBytes_bytes, List.append_nil, Val.size] at this ⊢
    rw [bg_66] at this; omega
  have hfresh : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rOut).size ≤ L) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) (([4, 43, 60, 78].erase 43).erase 4)
      (200 * cw L n tr) hashFresh := by
    simp only [Inverter.hashFresh, block_cons₂, block_one, copy]
    exact pc_le (pc_seqJ f1 (pc_seqJ f2 (pc_seqJ f3 f4))) (by omega)
  have m1 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rIn).size ≤ L + 4) (fun v => WInv L n e y v ∧ R v ∧ ∃ m, v.1 43 = .num m ∧ m ≤ L + 4) (Bg L n tr 0 S) [4, 43, 60, 78] ([4, 43, 60, 78].erase 43) (16 * cw L n tr) (.op 43 .length [rIn]) := by
    refine pc_opG (C := 16 * cw L n tr) (Or.inr (by decide)) (by decide) (by ob) ?_
      (fun _ _ hB hx => hB.upd hx) (by plin)
    intro v h _
    refine ⟨h.1.upd (by decide) _, hR _ _ _ (by decide) h.2.1, (v.1 rIn).toBytes.length,
      by simp [Mach.upd, Op.eval], ?_⟩
    exact (length_toBytes_le_size _).trans h.2.2
  have m2 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ ∃ m, v.1 43 = .num m ∧ m ≤ L + 4) (fun v => WInv L n e y v ∧ R v ∧ v.1 44 = .num 0) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) ([4, 43, 60, 78].erase 43) (16 * cw L n tr) (.op 44 .eq [43, c2L8]) := by
    refine pc_opG (C := 16 * cw L n tr) (Or.inr (by decide)) (by decide) (by ob) ?_
      (fun _ _ hB hx => hB.upd' hx) (by plin)
    intro v h _
    obtain ⟨m, hm, hle⟩ := h.2.2
    refine ⟨h.1.upd (by decide) _, hR _ _ _ (by decide) h.2.1, ?_⟩
    simp only [Mach.upd, Function.update_self, List.map, Op.eval, hm, h.1.consts.h2L8, c2L8,
      Val.num.injEq]
    rw [if_neg (by omega)]
  have m3 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ v.1 44 = .num 0) (fun v => WInv L n e y v ∧ R v ∧ v.1 44 = .num 0) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) ([4, 43, 60, 78].erase 43) (16 * cw L n tr) (.op 45 .take [c8, rIn]) := by pstepR
  have m4 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ v.1 44 = .num 0) (fun v => WInv L n e y v ∧ R v ∧ v.1 44 = .num 0) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) ([4, 43, 60, 78].erase 43) (16 * cw L n tr) (.op 46 .eq [45, cZeros8]) := by pstepR
  have m5 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ v.1 44 = .num 0) (fun v => WInv L n e y v ∧ R v ∧ v.1 47 = .num 0) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) ([4, 43, 60, 78].erase 43) (16 * cw L n tr) (.op 47 .mul [44, 46]) := by
    refine pc_opG (C := 16 * cw L n tr) (Or.inr (by decide)) (by decide) ?_ ?_
      (fun _ _ hB hx => hB.upd' hx) (by plin)
    · intro v h hb; simp [List.map, Op.eval, h.2.2, bsize, bits]
    · intro v h _
      refine ⟨h.1.upd (by decide) _, hR _ _ _ (by decide) h.2.1, ?_⟩
      simp [Mach.upd, List.map, Op.eval, h.2.2]
  have m6 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ v.1 47 = .num 0) (fun v => WInv L n e y v ∧ R v ∧ v.1 47 = .num 0 ∧ v.1 50 = .num 0) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) ([4, 43, 60, 78].erase 43) (16 * cw L n tr) (.op 50 .add [c0, c0]) := by
    refine pc_opG (C := 16 * cw L n tr) (Or.inr (by decide)) (by decide) ?_ ?_
      (fun _ _ hB hx => hB.upd' hx) (by plin)
    · intro v h hb; simp [List.map, Op.eval, h.1.consts.h0, bsize, bits]
    · intro v h _
      refine ⟨h.1.upd (by decide) _, hR _ _ _ (by decide) h.2.1, ?_, ?_⟩
      · simpa [Mach.upd] using h.2.2
      · simp [Mach.upd, List.map, Op.eval, h.1.consts.h0]
  have m7 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ v.1 47 = .num 0 ∧ v.1 50 = .num 0) (fun v => WInv L n e y v ∧ R v ∧ v.1 47 = .num 0 ∧ v.1 50 = .num 0) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) ([4, 43, 60, 78].erase 43) (1 + 1) (.ite 47 (Inverter.sampleRep rY 50) .skip) :=
    pc_ite_false (fun _ h => h.2.2.1) pc_skip
  have m8 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ v.1 47 = .num 0 ∧ v.1 50 = .num 0) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rOut).size ≤ L) (Bg L n tr 0 S) ([4, 43, 60, 78].erase 43) (([4, 43, 60, 78].erase 43).erase 4) (200 * cw L n tr + 1) (.ite 50 hashEmbed hashFresh) :=
    pc_ite_false (fun _ h => h.2.2.2) (pc_pre hfresh (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h))
  have hmiss : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rIn).size ≤ L + 4) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rOut).size ≤ L) (Bg L n tr 0 S) [4, 43, 60, 78] (([4, 43, 60, 78].erase 43).erase 4) (300 * cw L n tr) hashMiss := by
    simp only [Inverter.hashMiss, block_cons₂, block_one]
    exact pc_le (pc_seq m1 (pc_seq m2 (pc_seq m3 (pc_seq m4 (pc_seq m5 (pc_seq m6
      (pc_seq m7 m8))))))) (by omega)
  have k1 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rIn).size ≤ L + 4) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rIn).size ≤ L + 4) (Bg L n tr 0 S) [4, 43, 60, 78] [4, 43, 60, 78] (16 * cw L n tr) (.op 42 .append [41, cPadL]) := by pstepR
  have k2 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rIn).size ≤ L + 4) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rOut).size ≤ L) (Bg L n tr 0 S) [4, 43, 60, 78] ([4, 43, 60, 78].erase 4) (16 * cw L n tr) (.op rOut .take [cL, 42]) := by
    refine pc_opG (C := 16 * cw L n tr) (Or.inr (by decide)) (by decide) (by ob) ?_
      (fun _ _ hB hx => hB.upd hx) (by plin)
    intro v h _
    refine ⟨h.1.upd (by decide) _, hR _ _ _ (by decide) h.2.1, ?_⟩
    simp only [Mach.upd, Function.update_self, List.map, Op.eval, h.1.consts.hL, cL, toNat_num,
      Val.size, List.length_take]
    omega
  have p1 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rIn).size ≤ L + 4) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rIn).size ≤ L + 4) (Bg L n tr 0 S) [4, 43, 60, 78] [4, 43, 60, 78] (48 * cw L n tr) (.lookup 41 0 rIn) := by pstepR
  have p2 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rIn).size ≤ L + 4) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rIn).size ≤ L + 4) (Bg L n tr 0 S) [4, 43, 60, 78] [4, 43, 60, 78] (16 * cw L n tr) (.op 40 .eq [41, c0]) := by pstepR
  apply pc_fin
  case h =>
    simp only [Inverter.hash, block_cons₂, block_one]
    exact pc_seq p1 (pc_seq p2 (pc_ite hmiss (pc_seq k1 k2)))
  case hC => omega
  case hT => decide

theorem pc_hashShort (hn : 0 < n) (R : View → Prop)
    (hR : ∀ v d x, (40 ≤ d ∧ d < 100 ∨ d = 4) → R v → R (upd v d x))
    (hRi : ∀ v k x, R v → R (ins v 0 k x)) :
    PC (KT L n e tr) (fun v => WInv L n e y v ∧ R v ∧ (v.1 rIn).size ≤ L + 4)
      (fun v => WInv L n e y v ∧ R v ∧ (v.1 rOut).size ≤ L)
      (Bg L n tr Q S) [4, 43, 60, 78] [43, 60, 78] (400 * cw L n tr) Inverter.hash := by
  have hQ : ∀ r, r ∉ [3, 43, 60, 78] → Bg L n tr Q S r = Bg L n tr 0 S r := by
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h3, h43, h60, h78⟩ := h
    simp only [Bg, h3, h43, h60, h78, if_false]
  have hle : ∀ r, Bg L n tr 0 S r ≤ Bg L n tr Q S r := by
    intro r
    by_cases h : r ∈ [3, 43, 60, 78]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp only [bg_3, bg_43, bg_60, bg_78] <;> omega
    · rw [hQ r h]
  intro v hJ hB p hp
  have hB0 : BndX (Bg L n tr 0 S) [4, 43, 60, 78] v := by
    intro r hr
    by_cases h3 : r = 3
    · subst h3
      have h1 := hJ.2.2
      rw [size_eq_bsize] at h1
      rw [bg_3]; simp only [rIn] at h1; omega
    · rw [← hQ r (by simp_all)]; exact hB r hr
  have H := pc_hashShort0 (e := e) (y := y) (tr := tr) (S := S) hn R hR hRi v hJ hB0 p hp
  exact ⟨H.1, H.2.1, H.2.2.mono hle (fun _ h => h)⟩

end RsaPss.Proofs.Mach
