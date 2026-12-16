module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Cost
import RsaPss.Proofs.Machine.Tactic
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Machine.PriceSize
import all RsaPss.Proofs.Machine.PriceBase
import all RsaPss.Proofs.Machine.PriceTable
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import IntegerEncodingTheorems
import all IntegerEncoding
import all RsaVerify
import all CeilDiv

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

variable {K : Nat} {J : View → Prop} {B : Nat → Nat} {T : List Nat}

theorem pc_loopT {c : Nat} {body : Stmt} {Cb : Nat} (Jk : Nat → View → Prop)
    (hJk : ∀ k v, Jk k v → triesOf v = k) (hb : ∀ k, PC 0 (Jk (k + 1)) (Jk k) B T T Cb body)
    (hCb : Cb + 1 ≤ K) :
    PC K (fun v => Jk (triesOf v) v) (fun v => ∃ k, Jk k v) B T T 2 (.loop rTries c body) := by
  have key : ∀ k v, Jk k v → BndX B T v → ∀ p ∈ support (loopC c (execC body) k v),
      p.2 + K * triesOf p.1 ≤ K * k + 1 ∧ (∃ k, Jk k p.1) ∧ BndX B T p.1 := by
    intro k
    induction k with
    | zero =>
      intro v hJ hB p hp
      simp only [loopC, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨by simp [hJk 0 v hJ], ⟨0, hJ⟩, hB⟩
    | succ k ih =>
      intro v hJ hB p hp
      simp only [loopC] at hp
      split at hp
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        obtain ⟨q₁, h₁, q₂, h₂, rfl⟩ := hp
        have H1 := hb k v hJ hB q₁ h₁
        have H2 := ih q₁.1 H1.2.1 H1.2.2 q₂ h₂
        refine ⟨?_, H2.2⟩
        simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at H1 H2 ⊢
        rw [Nat.mul_succ]; omega
      · simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp; exact ⟨by simp only [hJk _ v hJ]; omega, ⟨_, hJ⟩, hB⟩
  intro v hJ hB p hp
  simp only [execC, support_map, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have H := key _ v hJ hB q hq
  exact ⟨by simp only [triesOf] at H ⊢; omega, H.2⟩

variable {L n e y tr Q S : Nat}

abbrev KT (L n e tr : Nat) : Nat :=
  max 1 (MulPow.popc e + (bits e - 1)) *
      MulPow.mulModPrice (Spec.ceilDiv (bits n) 8) (Spec.ceilDiv (bits n) 8) +
    bits e * (4 * Spec.ceilDiv (bits n) 8 + 9) + 64 * cw L n tr

abbrev NN (n : Nat) : Nat := (bits n + 7) / 8 + 1

theorem cw_ge (hn : 0 < n) : 9 ≤ cw L n tr := by
  have := one_le_bits hn
  simp only [cw, Spec.ceilDiv]; omega

theorem cw_pow (hn : 0 < n) :
    9 ≤ cw L n tr ∧ 9 * cw L n tr ≤ cw L n tr * cw L n tr ∧
      9 * (cw L n tr * cw L n tr) ≤ cw L n tr * cw L n tr * cw L n tr := by
  have h := cw_ge (L := L) (tr := tr) hn
  refine ⟨h, Nat.mul_le_mul_right _ h, ?_⟩
  have := Nat.mul_le_mul_right (cw L n tr * cw L n tr) h
  have e : cw L n tr * (cw L n tr * cw L n tr) = cw L n tr * cw L n tr * cw L n tr := by ring
  omega

def JT (L n e y k : Nat) (v : View) : Prop := WInv L n e y v ∧ triesOf v = k

theorem JT.upd {k : Nat} {v : View} (h : JT L n e y k v) {d : Nat} (hd : d ∉ constRegs)
    (hd' : d ≠ rTries) (x : Val) : JT L n e y k (upd v d x) :=
  ⟨h.1.upd hd x, (tries_upd hd' x).trans h.2⟩

macro "jtk" : tactic => `(tactic| first
  | jt
  | exact fun _ x h => JT.upd h (by decide) (by decide) x)

theorem prod_le1 {a b W : Nat} (ha : a + 1 ≤ W) (hb : b + 1 ≤ W) :
    (a + 1) * (b + 1) ≤ W * W := Nat.mul_le_mul ha hb

theorem prod_le21 {a b W : Nat} (ha : a + 1 ≤ 2 * W) (hb : b + 1 ≤ W) :
    (a + 1) * (b + 1) ≤ 2 * (W * W) := by
  have := Nat.mul_le_mul ha hb
  have e : 2 * W * W = 2 * (W * W) := by ring
  omega

set_option hygiene false in
macro "pprod1" : tactic => `(tactic| (
  simp only [List.map, Op.priceT, Op.price, NN]
  first
    | ((with_reducible refine prod_le1 ?_ ?_) <;> bnd)
    | ((with_reducible refine prod_le21 ?_ ?_) <;> bnd)))

set_option hygiene false in
macro "pstepk" : tactic => `(tactic| first
  | with_reducible apply pc_seqJ
  | ((with_reducible refine pc_op (C := 3 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jtk | ob | plin)
  | ((with_reducible refine pc_op (C := NN n * NN n) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jtk | ob | pprod1)
  | ((with_reducible refine pc_op (C := 2 * (NN n * NN n)) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jtk | ob | pprod1)
  | ((with_reducible refine pc_sample (C := 3 * cw L n tr) ?_ ?_ ?_ ?_ (ob_sample_n (L := L) (n := n) (e := e) (y := y) ?_ ?_) ?_) <;>
      first | nt | jtk | wj | bnd))

theorem exists_pc {K' : Nat} {J J' : View → Prop} {T T' : List Nat} {C X : Nat} {st : Stmt}
    (h : PC K' J J' B T T' C st) (hC : C + 1 ≤ X) : ∃ Cb, Cb + 1 ≤ X ∧ PC K' J J' B T T' Cb st :=
  ⟨C, hC, h⟩

abbrev mulEC (n e : Nat) : Nat :=
  MulPow.mulPowCost ((bits n + 7) / 8) ((bits n + 7) / 8) ((bits e + 7) / 8) (bits e)
    (MulPow.popc e) ((bits n + 7) / 8) + (bits n + 7) / 8 + 4

theorem pc_mulPowE {K' k d c a : Nat} (hd : d ∉ constRegs) (hd' : d ≠ rTries) (hc : c ∉ T)
    (ha : a ∉ T) (hBc : B c ≤ bits n) (hBa : B a ≤ bits n) (hBd : bits n ≤ B d) :
    PC K' (JT L n e y k) (JT L n e y k) B T T (mulEC n e) (.op d .mulPowMod [c, a, rE, rN]) := by
  refine pc_opV (Or.inr hd') ?_ (fun v h _ => JT.upd h hd hd' _) (fun _ _ hB hx => hB.upd' hx) ?_
  · intro v h _
    have hv := h.1
    simp only [List.map, Op.eval, bsize, hv.consts.hn, toNat_num, rN]
    simp only [hv.pos.ne', if_false]
    exact (bits_mono (Nat.mod_lt _ hv.pos).le).trans hBd
  · intro v h hB
    have hv := h.1
    have hsc := hB.size hc
    have hsa := hB.size ha
    have hn' : v.1 0 = .num n := hv.consts.hn
    have he' : v.1 1 = .num e := hv.consts.he
    have hsn : (Val.num n).size = (bits n + 7) / 8 := rfl
    have hse : (Val.num e).size = (bits e + 7) / 8 := rfl
    simp only [List.map, Op.priceOf, rE, rN, hn', he', hsn, hse, mulEC, toNat_num]
    have := MulPow.mulPowCost_mono (sb := (bits e + 7) / 8) (bb := bits e) (pc := MulPow.popc e)
      (sm := (bits n + 7) / 8) (show (v.1 c).size ≤ (bits n + 7) / 8 by omega)
      (show (v.1 a).size ≤ (bits n + 7) / 8 by omega)
    omega

def flipBlock (b : Nat) : Stmt := block [
  .op (b + 2) .sub [rN, b + 2],
  .op (b + 6) .lt [b + 2, cTop],
  .op (b + 7) .mod [b + 2, c256],
  .op (b + 8) .eq [b + 7, cBC],
  .op b .mul [b + 6, b + 8],
  .op (b + 4) .sub [rN, b + 1],
  .op (b + 8) .lt [b + 4, rN],
  .op (b + 1) .mul [b + 8, b + 4]]

set_option maxHeartbeats 1000000 in
theorem pc_flipBlock (hn : 0 < n) {b : Nat} (hb : b = 50 ∨ b = 140) (k : Nat) :
    PC 0 (JT L n e y (k + 1)) (JT L n e y (k + 1)) (Bg L n tr Q S) [4, 43, 60, 78]
      [4, 43, 60, 78] (24 * cw L n tr) (flipBlock b) := by
  have hW := cw_pow (L := L) (tr := tr) hn
  rcases hb with rfl | rfl <;>
  · apply pc_le
    · simp only [flipBlock, block_cons₂, block_one]
      iterate 7 (apply pc_seqJ; · pstepk)
      pstepk
    · omega

def sampleBody (c b : Nat) : Stmt := block [
    .sample (b + 1) rN,
    .op (b + 2) .mulPowMod [c, b + 1, rE, rN],
    .op (b + 6) .lt [b + 2, cTop],
    .op (b + 7) .mod [b + 2, c256],
    .op (b + 8) .eq [b + 7, cBC],
    .op b .mul [b + 6, b + 8],
    .ite b .skip (flipBlock b),
    .op rTries .sub [rTries, c1],
    .op (b + 3) .eq [b, c0]]

theorem sampleRep_eq (c b : Nat) : Inverter.sampleRep c b =
    block [.op b .add [c0, c0], lit (b + 3) 1, .loop rTries (b + 3) (sampleBody c b)] := rfl

theorem cw_nb : (bits n + 7) / 8 + 8 ≤ cw L n tr := by
  simp only [cw, Spec.ceilDiv]; omega

set_option maxHeartbeats 1000000 in
theorem pc_sampleBody (hn : 0 < n) {c b : Nat} (hcb : c = rY ∧ b = 50 ∨ c = c1 ∧ b = 140)
    (k : Nat) :
    PC 0 (JT L n e y (k + 1)) (JT L n e y k) (Bg L n tr Q S) [4, 43, 60, 78] [4, 43, 60, 78]
      (mulEC n e + 48 * cw L n tr)
      (sampleBody c b) := by
  have hW := cw_pow (L := L) (tr := tr) hn
  rcases hcb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · apply pc_le
    · simp only [sampleBody, block_cons₂, block_one]
      apply pc_seqJ; · pstepk
      apply pc_seqJ
      · exact pc_mulPowE (by decide) (by decide) (by decide) (by decide) (by bnd) (by bnd) (by bnd)
      iterate 4 (apply pc_seqJ; · pstepk)
      apply pc_seqJ
      · exact pc_fin (pc_ite pc_skip (pc_flipBlock (L := L) (e := e) (y := y) (tr := tr) (Q := Q) (S := S) hn (by decide) k)) le_rfl (by decide)
      apply pc_seq
      · refine pc_opG (J' := JT L n e y k) (C := 3 * cw L n tr) (Or.inl rfl) ?_ ?_ ?_
          (fun _ _ hB hx => hB.upd' hx) ?_
        · decide
        · exact fun v h hb => (ob_sub (by decide) (by bnd)) v h.1 hb
        · intro v h _
          refine ⟨h.1.upd (by decide) _, ?_⟩
          simp only [triesOf, Mach.upd, Function.update_self, List.map, Op.eval, toNat_num,
            h.1.consts.h1, rTries, c1]
          have := h.2; simp only [triesOf, rTries] at this; omega
        · plin
      · pstepk
    · omega

theorem sampleBody_lt_KT (hn : 0 < n) (he : e < n) :
    mulEC n e + 48 * cw L n tr + 1 ≤ KT L n e tr := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have h8 := cw_nb (L := L) (n := n) (tr := tr)
  have hbe := bits_mono he.le
  have e3 : Spec.ceilDiv (bits n) 8 = (bits n + 7) / 8 := by simp [Spec.ceilDiv]
  simp only [mulEC, KT, e3, MulPow.mulPowCost]
  generalize hm : (bits n + 7) / 8 = m at *
  have hse : (bits e + 7) / 8 ≤ m := by omega
  generalize (bits e + 7) / 8 = se at *
  have hmax : max (max m m) m = m := by simp
  rw [hmax]
  have hmm : (m + 1) * (m + 1) ≤ MulPow.mulModPrice m m := by
    unfold MulPow.mulModPrice; omega
  have h4 := Nat.mul_le_mul_left (bits e) (show 4 * se + 9 ≤ 4 * m + 9 by omega)
  split
  · rename_i hb0
    rw [hb0] at h4 ⊢
    have := Nat.le_mul_of_pos_left (MulPow.mulModPrice m m) (show 0 < max 1 (MulPow.popc e + (0 - 1)) by omega)
    omega
  · have := Nat.mul_le_mul_right (MulPow.mulModPrice m m)
      (show MulPow.popc e + (bits e - 1) ≤ max 1 (MulPow.popc e + (bits e - 1)) from le_max_right _ _)
    omega

theorem pc_sampleRep0 (hn : 0 < n) {c b : Nat} (hcb : c = rY ∧ b = 50 ∨ c = c1 ∧ b = 140) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S)
      [4, 43, 60, 78] [4, 43, 60, 78] (32 * cw L n tr + 2) (Inverter.sampleRep c b) := by
  have hW := cw_pow (L := L) (tr := tr) hn
  by_cases he : e < n
  swap
  · intro v hv; exact absurd hv.lt he
  rw [sampleRep_eq]
  have hL := pc_loopT (K := KT L n e tr) (c := b + 3) (JT L n e y)
    (fun _ _ h => h.2) (pc_sampleBody (L := L) (e := e) (y := y) (tr := tr) (Q := Q) (S := S) hn hcb)
    (sampleBody_lt_KT hn he)
  have hL' := pc_post (pc_pre hL (fun v h => (⟨h, rfl⟩ : JT L n e y (triesOf v) v))
    (fun _ h => h)) (fun _ ⟨_, h⟩ => h.1) (fun _ h => h)
  rcases hcb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [block_cons₂, block_one, lit]
    have h1 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y)
        (Bg L n tr Q S) [4, 43, 60, 78] [4, 43, 60, 78] (16 * cw L n tr) (.op 50 .add [c0, c0]) := by
      pstep
    have h2 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y)
        (Bg L n tr Q S) [4, 43, 60, 78] [4, 43, 60, 78] (16 * cw L n tr) (.const (50 + 3) (.num 1)) := by
      pstep
    exact pc_le (pc_seqJ h1 (pc_seqJ h2 hL')) (by omega)
  · simp only [block_cons₂, block_one, lit]
    have h1 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y)
        (Bg L n tr Q S) [4, 43, 60, 78] [4, 43, 60, 78] (16 * cw L n tr) (.op 140 .add [c0, c0]) := by
      pstep
    have h2 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y)
        (Bg L n tr Q S) [4, 43, 60, 78] [4, 43, 60, 78] (16 * cw L n tr) (.const (140 + 3) (.num 1)) := by
      pstep
    exact pc_le (pc_seqJ h1 (pc_seqJ h2 hL')) (by omega)

theorem pc_sampleRep (hn : 0 < n) {c b : Nat} (hcb : c = rY ∧ b = 50 ∨ c = c1 ∧ b = 140)
    (hT : ∀ r ∈ T, r ∈ [4, 43, 60, 78]) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S)
      T T (32 * cw L n tr + 2) (Inverter.sampleRep c b) :=
  pc_lift (pc_sampleRep0 hn hcb) (by rcases hcb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) hT

def ibBody (h m b : Nat) : Stmt := block [
    .op (b + 1) .i2osp [b, c4],
    .op (b + 2) .append [h, b + 1],
    .op (b + 3) .mul [b, cL],
    .op (b + 4) .drop [b + 3, m],
    .op (b + 5) .append [b + 4, cPadL],
    .op (b + 6) .take [cL, b + 5],
    .op (b + 7) .append [b + 6, cByte0],
    .insert 0 (b + 2) (b + 7),
    .op b .add [b, c1]]

theorem insertBlocks_eq (h m b : Nat) :
    insertBlocks h m b = .seq (.op b .add [c0, c0]) (.loop cB c1 (ibBody h m b)) := rfl

def JB (L n e y b k : Nat) (v : View) : Prop :=
  WInv L n e y v ∧ ∃ m, v.1 b = .num m ∧ m + k ≤ mgfBlocks L n

theorem bits_le_maskLen {L n x : Nat} (hx : x ≤ maskLen L n) : bits x ≤ bits n := by
  refine (bits_le_self x).trans (hx.trans ?_)
  simp only [maskLen, emLen, Spec.ceilDiv]; omega

theorem sq_le_pow (t : Nat) : (t + 2) ^ 2 ≤ 4 * 2 ^ (8 * t) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have e : 2 ^ (8 * (t + 1)) = 256 * 2 ^ (8 * t) := by ring
    have h2 : (t + 1 + 2) ^ 2 ≤ 256 * (t + 2) ^ 2 := by
      have := Nat.pow_le_pow_left (show t + 1 + 2 ≤ 16 * (t + 2) by omega) 2
      rw [show (16 * (t + 2)) ^ 2 = 256 * (t + 2) ^ 2 by ring] at this
      exact this
    have h3 := Nat.mul_le_mul_left 256 ih
    rw [e]; linarith

theorem size_sq_le (x : Nat) : ((Val.num x).size + 1) ^ 2 ≤ 4 * (x + 1) := by
  rw [show (Val.num x).size = (bits x + 7) / 8 from rfl]
  rcases Nat.eq_zero_or_pos ((bits x + 7) / 8) with h0 | hpos
  · rw [h0]; omega
  · obtain ⟨t, ht⟩ : ∃ t, (bits x + 7) / 8 = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [ht]
    have hb : 1 ≤ bits x := by omega
    have hx : 2 ^ (bits x - 1) ≤ x := by
      by_contra hc
      have := (bits_le_iff x (bits x - 1)).2 (by omega)
      omega
    have h8 : 8 * t ≤ bits x - 1 := by omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h8
    have := sq_le_pow t
    nlinarith

theorem size_prod_le (x z : Nat) :
    ((Val.num x).size + 1) * ((Val.num z).size + 1) ≤ 2 * (x + 1) + 2 * (z + 1) := by
  have h1 := size_sq_le x
  have h2 := size_sq_le z
  nlinarith [sq_nonneg (((Val.num x).size : Int) - (Val.num z).size)]

macro "jtb" : tactic => `(tactic| first
  | jt
  | exact fun _ x h => ⟨WInv.upd h.1 (by decide) x, by
      simpa [Mach.upd, Function.update_apply] using h.2⟩)

set_option hygiene false in
macro "pstepb" : tactic => `(tactic| first
  | with_reducible apply pc_seqJ
  | ((with_reducible refine pc_op (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jtb | ob | plin)
  | ((with_reducible refine pc_insert (C := 96 * cw L n tr) ?_ ?_ ?_ ?_) <;>
      first | nt | bnd |
        (exact fun v h hb => ⟨(ins0_inv (by nt) (by bnd)) v h.1 hb, h.2⟩)))

abbrev ibC (L n tr : Nat) : Nat := 240 * cw L n tr

set_option maxHeartbeats 1000000 in
theorem pc_ibBody (hn : 0 < n) {h m b : Nat}
    (hr : h = 70 ∧ m = 71 ∧ b = 90 ∨ h = 150 ∧ m = 151 ∧ b = 180) (k : Nat) :
    PC (KT L n e tr) (JB L n e y b (k + 1)) (JB L n e y b k)
      (Bg L n tr Q S) [4, 43, 60, 78] [4, 43, 60, 78] (ibC L n tr - 1)
      (ibBody h m b) := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have hml := mgfBlocks_le L n
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · apply pc_le
    · simp only [ibBody, block_cons₂, block_one]
      iterate 2 (apply pc_seqJ; · pstepb)
      apply pc_seqJ
      · refine pc_opV (C := 4 * cw L n tr) (Or.inr (by decide)) ?_ ?_
          (fun _ _ hB hx => hB.upd' hx) ?_
        · exact fun v h hb => (ob_mul (by decide) (by decide) (by bnd)) v h.1 hb
        · exact fun v h _ => ⟨WInv.upd h.1 (by decide) _, by
            simpa [Mach.upd, Function.update_apply] using h.2⟩
        · intro v hv _
          obtain ⟨x, hx, hk⟩ := hv.2
          have hL : v.1 cL = .num L := hv.1.consts.hL
          simp only [cL] at hL
          simp only [List.map, Op.priceOf, Op.price, hx, hL]
          have := size_prod_le x L
          bnd
      iterate 5 (apply pc_seqJ; · pstepb)
      refine pc_opG (C := 16 * cw L n tr) (Or.inr (by decide)) (by decide) ?_ ?_
        (fun _ _ hB hx => hB.upd' hx) (by plin)
      · intro v hv _
        obtain ⟨x, hx, hk⟩ := hv.2
        simp only [List.map, Op.eval, bsize, hv.1.consts.h1, toNat_num, c1, hx]
        exact (bits_le_maskLen (L := L) (n := n) (by omega)).trans (by bnd)
      · intro v hv _
        refine ⟨hv.1.upd (by decide) _, ?_⟩
        obtain ⟨x, hx, hk⟩ := hv.2
        simp only [Mach.upd, Function.update_self, List.map, Op.eval, hv.1.consts.h1, toNat_num,
          c1, hx]
        exact ⟨_, rfl, by omega⟩
    · simp only [ibC]; omega

theorem pc_insertBlocks0 (hn : 0 < n) {h m b : Nat}
    (hr : h = 70 ∧ m = 71 ∧ b = 90 ∨ h = 150 ∧ m = 151 ∧ b = 180) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S)
      [4, 43, 60, 78] [4, 43, 60, 78]
      (16 * cw L n tr + (mgfBlocks L n * ibC L n tr + 2))
      (insertBlocks h m b) := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have e1 : ibC L n tr - 1 + 1 = ibC L n tr := by simp only [ibC]; omega
  have hl := pc_loopI (K := KT L n e tr) (J := fun v =>
      WInv L n e y v ∧ v.1 b = .num 0) (J' := WInv L n e y) (f := cB) (c := c1)
    (N := mgfBlocks L n) (JB L n e y b) (fun v h => ⟨⟨h.1, 0, h.2, by omega⟩,
      by rw [h.1.consts.hB]; rfl⟩)
    (pc_ibBody (Q := Q) (S := S) hn hr) (fun _ _ h => h.1)
  rw [e1] at hl
  rw [insertBlocks_eq]
  refine pc_seq (pc_opG (C := 16 * cw L n tr) (Or.inr ?_) (by rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) ?_ ?_ (fun _ _ hB hx => hB.upd' hx) ?_) hl
  · rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  · intro v hv _; simp [List.map, Op.eval, bsize, hv.consts.h0, bits]
  · intro v hv _
    refine ⟨hv.upd (by rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) _, ?_⟩
    simp [Mach.upd, List.map, Op.eval, hv.consts.h0]
  · rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> plin

theorem pc_insertBlocks (hn : 0 < n) {h m b : Nat}
    (hr : h = 70 ∧ m = 71 ∧ b = 90 ∨ h = 150 ∧ m = 151 ∧ b = 180)
    (hT : ∀ r ∈ T, r ∈ [4, 43, 60, 78]) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S)
      T T (16 * cw L n tr + (mgfBlocks L n * ibC L n tr + 2))
      (insertBlocks h m b) :=
  pc_lift (pc_insertBlocks0 hn hr) (by rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) hT

macro "stmt_simpH" : tactic => `(tactic| simp only [block_cons₂, block_one, copy, lit, litBytes,
  Inverter.hash, Inverter.hashFresh, Inverter.program, Inverter.hashMiss, Inverter.hashEmbed])


set_option maxHeartbeats 2000000 in
theorem pc_program70 (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [4, 78] [4]
      (700 * cw L n tr + 3 * Q) (Inverter.program 52 60 70) := by
  apply pc_fin
  case h =>
    simp only [Inverter.program, block_cons₂, block_one]
    repeat pstep
  case hC => omega
  case hT => decide

set_option hygiene false in
macro "pstepE" : tactic => `(tactic| first
  | ((with_reducible apply pc_seqJ); (· first
      | ((with_reducible refine pc_insertBlocks hn (Or.inl ⟨rfl, rfl, rfl⟩) ?_); decide)))
  | ((with_reducible apply pc_seq); (· first
      | ((with_reducible refine pc_pre (pc_program70 hn) (fun _ h => h) ?_); decide)))
  | pstep)

def embedC (L n tr Q : Nat) : Nat :=
  mgfBlocks L n * ibC L n tr + 1100 * cw L n tr + 10 * Q + 2

set_option maxHeartbeats 4000000 in
theorem pc_hashEmbed (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [4, 60, 78] []
      (embedC L n tr Q) hashEmbed := by
  have hW := cw_pow (L := L) (tr := tr) hn
  apply pc_fin
  case h =>
    simp only [Inverter.hashEmbed, block_cons₂, block_one, copy]
    repeat pstepE
  case hC => simp only [embedC]; omega
  case hT => decide

def missC (L n tr Q : Nat) : Nat :=
  mgfBlocks L n * ibC L n tr + 1300 * cw L n tr + 14 * Q + 8

set_option maxHeartbeats 1000000 in
theorem pc_hashMiss (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [4, 43, 60, 78] [43, 60, 78]
      (missC L n tr Q) hashMiss := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have h2 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [4, 60, 78]
      [4, 60, 78] (32 * cw L n tr + 4) (.ite 47 (Inverter.sampleRep rY 50) .skip) :=
    pc_fin (pc_ite (pc_sampleRep hn (Or.inl ⟨rfl, rfl⟩) (by decide)) pc_skip) (by omega)
      (by decide)
  have h3 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [4, 60, 78]
      [43, 60, 78] (embedC L n tr Q + 1) (.ite 50 hashEmbed hashFresh) := by
    have hF : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [4, 60, 78]
        [60, 78] (400 * cw L n tr + 5 * Q) hashFresh := by
      apply pc_fin
      case h =>
        simp only [Inverter.hashFresh, block_cons₂, block_one, copy]
        repeat pstep
      case hC => omega
      case hT => decide
    apply pc_fin
    case h => exact pc_iteM (pc_hashEmbed hn) hF
    case hC => simp only [embedC]; omega
    case hT => decide
  apply pc_fin
  case h =>
    simp only [Inverter.hashMiss, block_cons₂, block_one]
    iterate 6 pstep
    exact pc_seq (pc_pre h2 (fun _ h => h) (by decide)) h3
  case hC => simp only [missC, embedC]; omega
  case hT => decide

def PInv (L n e y tr : Nat) (v : View) : Prop :=
  WInv L n e y v ∧ BndX (Bg L n tr 0 0) [3, 4, 43, 60, 78] v

def hashC (L n tr Q : Nat) : Nat :=
  mgfBlocks L n * ibC L n tr + 1500 * cw L n tr + 17 * Q

set_option maxHeartbeats 1000000 in
theorem pc_hash (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [4, 43, 60, 78] [43, 60, 78]
      (hashC L n tr Q) Inverter.hash := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have h3 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [4, 43, 60, 78]
      [43, 60, 78] (missC L n tr Q + 1)
      (.ite 40 hashMiss (block [.op 42 .append [41, cPadL], .op rOut .take [cL, 42]])) := by
    have hH : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [4, 43, 60, 78]
        [43, 60, 78] (100 * cw L n tr)
        (block [.op 42 .append [41, cPadL], .op rOut .take [cL, 42]]) := by
      apply pc_fin
      case h =>
        simp only [block_cons₂, block_one]
        repeat pstep
      case hC => omega
      case hT => decide
    apply pc_fin
    case h => exact pc_iteM (pc_hashMiss hn) hH
    case hC => simp only [missC]; omega
    case hT => decide
  apply pc_fin
  case h =>
    simp only [Inverter.hash, block_cons₂, block_one]
    iterate 2 pstep
    exact h3
  case hC => simp only [hashC, missC]; omega
  case hT => decide

end RsaPss.Proofs.Mach
