module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Cost
import RsaPss.Proofs.Machine.Tactic
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Machine.PriceSize
import all RsaPss.Proofs.Machine.PriceBase
import all RsaPss.Proofs.Machine.PriceTable
import all RsaPss.Proofs.Machine.PriceHash
import all RsaPss.Proofs.Machine.PriceShortHash
import all RsaPss.Proofs.Machine.PriceResult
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

variable {K : Nat} {J J' : View → Prop} {B : Nat → Nat} {T : List Nat} {C : Nat}

theorem pc_opJ {d : Nat} {o : Op} {args : List Nat}
    (hK : K = 0 ∨ d ≠ rTries) (hargs : ∀ r ∈ args, r ∉ T)
    (hv : ∀ v, J v → BndX B T v → bsize (o.eval (args.map v.1)) ≤ B d)
    (hC : o.priceT (args.map fun r => (B r + 7) / 8) (args.map B) ((B d + 7) / 8) ≤ C)
    (hJ : ∀ v, J v → BndX B T v → J' (upd v d (o.eval (args.map v.1)))) :
    PC K J J' B T (T.erase d) C (.op d o args) :=
  pc_opG hK hargs hv hJ (fun _ _ hB hx => hB.upd hx) hC

variable {L n e y tr Q S : Nat}

theorem Bg_mono {Q Q' S S' : Nat} (hQ : Q ≤ Q') (hS : S ≤ S') (r : Nat) :
    Bg L n tr Q S r ≤ Bg L n tr Q' S' r := by
  simp only [Bg]; split_ifs <;> omega

theorem Bg_eq {Q Q' S : Nat} {r : Nat} (h3 : r ≠ 3) (h43 : r ≠ 43) (h60 : r ≠ 60) (h78 : r ≠ 78) :
    Bg L n tr Q S r = Bg L n tr Q' S r := by
  simp only [Bg, h3, h43, h60, h78, if_false]

abbrev TF : List Nat := [3, 4, 43, 60, 78]

theorem pc_msgHash (hn : 0 < n) (hT : ∀ r ∈ T, r ∈ TF) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) T [3, 43, 60, 78]
      (hashC L n tr S + 32 * cw L n tr + 2 * S) (hashCall 221 200) := by
  have h1 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr S S) TF [4, 43, 60, 78]
      (16 * cw L n tr + 2 * S) (copy rIn 200) := by
    simp only [copy]
    refine pc_opE (C := 16 * cw L n tr + 2 * S) ?_ ?_ ?_ ?_ ?_ <;> first | nt | hk | jt | ob | plin
  have h3 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr S S) [43, 60, 78]
      [43, 60, 78] (16 * cw L n tr) (copy 221 rOut) := by
    simp only [copy]
    refine pc_op (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_ <;> first | nt | hk | jt | ob | plin
  have h := pc_seq h1 (pc_seq (pc_hash (Q := S) (S := S) hn) h3)
  simp only [hashCall, block_cons₂, block_one]
  refine pc_le (pc_tab h ?_ ?_) (by omega)
  · intro r hr
    refine ⟨fun hm => hr (hT r hm), Bg_mono (Nat.zero_le _) le_rfl r⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    refine ⟨by simp [hr.2.1, hr.2.2.1, hr.2.2.2], ?_⟩
    rw [Bg_eq (Q' := 0) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2]

theorem pc_hashCall253 (hn : 0 < n) (hT : ∀ r ∈ T, r ∈ TF) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) T [43, 60, 78]
      (hashC L n tr 0 + 32 * cw L n tr) (hashCall 253 252) := by
  have h1 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) TF [4, 43, 60, 78]
      (16 * cw L n tr) (copy rIn 252) := by
    simp only [copy]
    refine pc_opE (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_ <;> first | nt | hk | jt | ob | plin
  have h3 : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) [43, 60, 78]
      [43, 60, 78] (16 * cw L n tr) (copy 253 rOut) := by
    simp only [copy]
    refine pc_op (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_ <;> first | nt | hk | jt | ob | plin
  have h := pc_seq (pc_pre h1 (fun _ h => h) hT) (pc_seq (pc_hash (Q := 0) (S := S) hn) h3)
  simp only [hashCall, block_cons₂, block_one]
  exact pc_le h (by omega)

set_option maxHeartbeats 4000000 in
theorem pc_verifyDB (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) TF TF
      (hashC L n tr 0 + 1000 * cw L n tr) verifyDB := by
  have hc := pc_hashCall253 (L := L) (e := e) (y := y) (tr := tr) (S := S) (T := TF) hn
    (fun _ h => h)
  have hW := cw_pow (L := L) (tr := tr) hn
  have hin : PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) TF [43, 60, 78]
      (hashC L n tr 0 + 32 * cw L n tr + 5 * (16 * cw L n tr)) (block [
        .op 248 .length [240], .op 249 .sub [248, cL], .op 250 .drop [249, 240],
        .op 251 .append [cZeros8, 221], .op 252 .append [251, 250],
        hashCall 253 252]) := by
    apply pc_le
    · simp only [block_cons₂, block_one]
      repeat (first | (with_reducible exact hc) | pstep)
    · omega
  apply pc_fin
  case h =>
    simp only [verifyDB]
    rw [block_cons₂, block_cons₂, block_cons₂, block_cons₂, block_cons₂, block_cons₂, block_cons₂,
      block_cons₂, block_cons₂, block_cons₂, block_one]
    repeat (first | (with_reducible exact hin) | pstep)
  case hC => omega
  case hT => decide

def RM (L n k : Nat) (v : View) : Prop :=
  (v.1 233).toBytes.length + k * L ≤ mgfBlocks L n * L ∧ (v.1 234).toNat + k = mgfBlocks L n

theorem RM_upd {k d : Nat} (h233 : d ≠ 233) (h234 : d ≠ 234) {v : View} (h : RM L n k v)
    (x : Val) : RM L n k (upd v d x) := by
  simpa [RM, upd, Function.update_of_ne (Ne.symm h233), Function.update_of_ne (Ne.symm h234)]
    using h

theorem toBytes_length_le_size (x : Val) : x.toBytes.length ≤ x.size := by
  cases x <;> simp [Val.toBytes, Val.size]

def JM (L n e y k : Nat) (v : View) : Prop := WInv L n e y v ∧ RM L n k v

set_option maxHeartbeats 4000000 in
theorem pc_mgfBody (hn : 0 < n) (k : Nat) :
    PC (KT L n e tr) (JM L n e y (k + 1)) (JM L n e y k) (Bg L n tr 0 S) TF TF
      (500 * cw L n tr) (block [
        .op 235 .i2osp [234, c4], .op 236 .append [228, 235],
        hashCall 237 236,
        .op 233 .append [233, 237],
        .op 234 .add [234, c1]]) := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have kp : ∀ {d : Nat}, d ∉ constRegs → d ≠ 233 → d ≠ 234 → ∀ v x, JM L n e y (k + 1) v →
      JM L n e y (k + 1) (upd v d x) :=
    fun hc h1 h2 v x h => ⟨h.1.upd hc x, RM_upd h1 h2 h.2 x⟩
  have s1 : PC (KT L n e tr) (JM L n e y (k + 1)) (JM L n e y (k + 1)) (Bg L n tr 0 S) TF TF
      (16 * cw L n tr) (.op 235 .i2osp [234, c4]) := by
    refine pc_op ?_ ?_ ?_ (kp (d := 235) (by decide) (by decide) (by decide)) ?_ ?_ <;>
      first | nt | hk | ob | plin
  have s2 : PC (KT L n e tr) (JM L n e y (k + 1)) (JM L n e y (k + 1)) (Bg L n tr 0 S) TF TF
      (16 * cw L n tr) (.op 236 .append [228, 235]) := by
    refine pc_op ?_ ?_ ?_ (kp (d := 236) (by decide) (by decide) (by decide)) ?_ ?_ <;>
      first | nt | hk | ob | plin
  have s3 : PC (KT L n e tr) (JM L n e y (k + 1))
      (fun v => WInv L n e y v ∧ RM L n (k + 1) v ∧ (v.1 rIn).size ≤ L + 4) (Bg L n tr 0 S) TF
      [4, 43, 60, 78] (16 * cw L n tr) (copy rIn 236) := by
    simp only [copy]
    refine pc_post (T'' := TF.erase rIn) (pc_opJ (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_)
      (fun _ h => h) (by decide)
    · hk
    · nt
    · ob
    · plin
    · intro v h hB
      have h236 : 8 * (v.1 236).toBytes.length ≤ 8 * (L + 4) :=
        (hB.len (r := 236) (by decide)).trans (by bg_simp <;> omega)
      refine ⟨h.1.upd (by decide) _, RM_upd (by decide) (by decide) h.2 _, ?_⟩
      simp only [upd, Function.update_self, Op.eval, List.map, Val.size, h.1.consts.hEmpty,
        toBytes_bytes, List.append_nil]
      omega
  have s4 := pc_hashShort (L := L) (e := e) (y := y) (tr := tr) (Q := 0) (S := S) hn
    (RM L n (k + 1)) (fun v d x hd h => RM_upd (by omega) (by omega) h x) (fun v _ _ h => h)
  have s5 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ RM L n (k + 1) v ∧ (v.1 rOut).size ≤ L)
      (fun v => JM L n e y (k + 1) v ∧ (v.1 237).toBytes.length ≤ L) (Bg L n tr 0 S) [43, 60, 78]
      [43, 60, 78] (16 * cw L n tr) (copy 237 rOut) := by
    simp only [copy]
    refine pc_opG (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ (fun _ _ hB hx => hB.upd' hx) ?_
    · hk
    · nt
    · ob
    · intro v h _
      refine ⟨⟨h.1.upd (by decide) _, RM_upd (by decide) (by decide) h.2.1 _⟩, ?_⟩
      have := toBytes_length_le_size (v.1 rOut)
      simp only [upd, Function.update_self, Op.eval, List.map, h.1.consts.hEmpty, toBytes_bytes,
        List.append_nil]
      omega
    · plin
  have s6 : PC (KT L n e tr) (fun v => JM L n e y (k + 1) v ∧ (v.1 237).toBytes.length ≤ L)
      (fun v => WInv L n e y v ∧ (v.1 233).toBytes.length + k * L ≤ mgfBlocks L n * L ∧
        (v.1 234).toNat + (k + 1) = mgfBlocks L n) (Bg L n tr 0 S) [43, 60, 78]
      [43, 60, 78] (16 * cw L n tr) (.op 233 .append [233, 237]) := by
    have hle : ∀ v : View, (fun v => JM L n e y (k + 1) v ∧ (v.1 237).toBytes.length ≤ L) v →
        (v.1 233).toBytes.length + (v.1 237).toBytes.length + k * L ≤ mgfBlocks L n * L :=
      fun v h => by have := h.1.2.1; rw [Nat.add_mul, Nat.one_mul] at this; omega
    refine pc_opG (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ (fun _ _ hB hx => hB.upd' hx) ?_
    · hk
    · nt
    · intro v h _
      have h1 := hle v h
      have h2 := mgfBlocks_mul_le L n
      simp only [Op.eval, List.map, bsize, List.length_append]
      bg_simp
      generalize k * L = kl at h1
      simp only [modulusLength, maskLen, emLen, Spec.ceilDiv] at h2 ⊢
      omega
    · intro v h _
      have h1 := hle v h
      refine ⟨h.1.1.upd (by decide) _, ?_, ?_⟩
      · simp only [upd, Function.update_self, Op.eval, List.map, toBytes_bytes, List.length_append]
        omega
      · simpa [upd, Function.update_of_ne (show (234 : Nat) ≠ 233 by decide)] using h.1.2.2
    · plin
  have s7 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ (v.1 233).toBytes.length + k * L ≤
        mgfBlocks L n * L ∧ (v.1 234).toNat + (k + 1) = mgfBlocks L n) (JM L n e y k)
      (Bg L n tr 0 S) [43, 60, 78] [43, 60, 78] (16 * cw L n tr) (.op 234 .add [234, c1]) := by
    refine pc_opG (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ (fun _ _ hB hx => hB.upd' hx) ?_
    · hk
    · nt
    · intro v h _
      simp only [Op.eval, List.map, bsize, h.1.consts.h1, toNat_num]
      bg_simp
      have h3 := h.2.2
      exact bits_le_maskLen (L := L) (by have := mgfBlocks_le L n; omega)
    · intro v h _
      refine ⟨h.1.upd (by decide) _, ?_, ?_⟩
      · simpa [upd, Function.update_of_ne (show (233 : Nat) ≠ 234 by decide)] using h.2.1
      · simp only [upd, Function.update_self, Op.eval, List.map, h.1.consts.h1, toNat_num]
        omega
    · plin
  have hc := pc_seq s1 (pc_seq s2 (pc_seq (pc_seq s3 (pc_seq (pc_pre s4 (fun _ h => h)
    (fun _ h => h)) s5)) (pc_seq s6 s7)))
  simp only [block_cons₂, block_one, hashCall]
  exact pc_fin hc (by omega) (by decide)

theorem pc_mgfLoop (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (Bg L n tr 0 S) TF TF
      (mgfBlocks L n * (501 * cw L n tr) + 2 + 32 * cw L n tr) mgfLoop := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have h1 : PC (KT L n e tr) (WInv L n e y) (fun v => WInv L n e y v ∧ (v.1 233).toBytes = [])
      (Bg L n tr 0 S) TF TF (16 * cw L n tr) (copy 233 cEmpty) := by
    simp only [copy]
    refine pc_opG (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ (fun _ _ hB hx => hB.upd' hx) ?_
    · hk
    · nt
    · ob
    · intro v h _
      refine ⟨h.upd (by decide) _, ?_⟩
      simp [upd, Op.eval, h.consts.hEmpty]
    · plin
  have h2 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ (v.1 233).toBytes = [])
      (JM L n e y (mgfBlocks L n)) (Bg L n tr 0 S) TF TF (16 * cw L n tr)
      (.op 234 .add [c0, c0]) := by
    refine pc_opG (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ (fun _ _ hB hx => hB.upd' hx) ?_
    · hk
    · nt
    · intro v h _
      simp [Op.eval, bsize, h.1.consts.h0, bits]
    · intro v h _
      refine ⟨h.1.upd (by decide) _, ?_, ?_⟩
      · simp [upd, Function.update_of_ne (show (233 : Nat) ≠ 234 by decide), h.2]
      · simp [upd, Op.eval, h.1.consts.h0]
    · plin
  have h3 : PC (KT L n e tr) (JM L n e y (mgfBlocks L n)) (WInv L n e y) (Bg L n tr 0 S) TF TF
      (mgfBlocks L n * (500 * cw L n tr + 1) + 2) (.loop cB c1 (block [
        .op 235 .i2osp [234, c4], .op 236 .append [228, 235],
        hashCall 237 236,
        .op 233 .append [233, 237],
        .op 234 .add [234, c1]])) :=
    pc_loopI (JM L n e y) (fun v h => ⟨h, by rw [h.1.consts.hB]; rfl⟩)
      (fun k => pc_mgfBody (L := L) (e := e) (y := y) (tr := tr) (S := S) hn k)
      (fun _ _ h => h.1)
  have h := pc_seq h1 (pc_seq h2 h3)
  simp only [mgfLoop, block_cons₂, block_one]
  refine pc_le h ?_
  have : mgfBlocks L n * (500 * cw L n tr + 1) ≤ mgfBlocks L n * (501 * cw L n tr) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

def R201 (v : View) : Prop := ∃ l, v.1 201 = .bytes l

theorem pc_W {J J' : View → Prop} {T T' : List Nat} {C : Nat} {st : Stmt}
    (h : PC (KT L n e tr) J J' (Bg L n tr 0 S) T T' C st) (hD : ∀ r ∈ [201, 204], r ∉ writes st)
    (hDT : ∀ r ∈ [201, 204], r ∉ T) : PC (KT L n e tr) J J' (BgW L n tr S) T T' C st :=
  pc_tabF [201, 204] h hD
    (fun r => by simp only [BgW]; split_ifs <;> subst_vars <;> simp [Bg] <;> omega)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [BgW, hr.1, hr.2])
    (fun r hr _ => hDT r hr)

def verBC (L n tr S : Nat) : Nat :=
  240 * (cw L n tr * cw L n tr * cw L n tr) + 2 * (mgfBlocks L n * ibC L n tr) +
    mgfBlocks L n * (501 * cw L n tr) + 5800 * cw L n tr + 19 * S

def verBS : Stmt := block [
    .op 204 .os2ip [201],
    .op 205 .mod [rN, c2], .op 206 .eq [205, c1],
    .op 207 .lt [rE, rN], .op 208 .lt [cBits, c16385],
    .op 209 .lt [cBits, c3073], .op 210 .bits [rE], .op 211 .lt [210, c65],
    .op 212 .add [209, 211], .op 213 .lt [c0, 212],
    .op 214 .lt [204, rN],
    .op 215 .mul [206, 207], .op 215 .mul [215, 208], .op 215 .mul [215, 213],
    .op 215 .mul [215, 214],
    .ite 215 (block [
      .op 216 .powMod [204, rE, rN],
      .op 218 .i2osp [216, cEm],
      .op 219 .length [218], .op 220 .eq [219, cEm],
      .ite 220 (block [
        hashCall 221 200,
        .op 222 .lt [cEm, c2L2],
        .ite 222 .skip (block [
          .op 223 .sub [219, c1], .op 224 .drop [223, 218], .op 225 .eq [224, cByteBC],
          .ite 225 (block [
            .op 226 .take [cMLen, 218],
            .op 227 .drop [cMLen, 218], .op 228 .take [cL, 227],
            .op 229 .clearTop [cUnused, 226], .op 230 .eq [229, 226],
            .op 231 .lt [cMaxMask, cMLen],
            .op 232 .eq [231, c0], .op 232 .mul [230, 232],
            .ite 232 (.seq mgfLoop verifyDB) .skip]) .skip])]) .skip]) .skip]

set_option maxHeartbeats 8000000 in
theorem pc_verB (hn : 0 < n) :
    PC (KT L n e tr) (WInv L n e y) (WInv L n e y) (BgW L n tr S) (TF ++ [204]) TF
      (verBC L n tr S) verBS := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have Hm := pc_W (pc_msgHash (L := L) (e := e) (y := y) (tr := tr) (S := S)
    (T := (TF ++ [204]).erase 204) hn (by decide)) (by decide) (by decide)
  have Hv := pc_W (pc_pre (pc_seq (pc_mgfLoop (L := L) (e := e) (y := y) (tr := tr) (S := S) hn)
    (pc_verifyDB (L := L) (e := e) (y := y) (tr := tr) (S := S) hn)) (fun _ h => h)
    (T := [3, 43, 60, 78]) (by decide)) (by decide) (by decide)
  apply pc_fin
  case h =>
    simp only [verBS, block_cons₂, block_one]
    repeat (first | (with_reducible exact Hm) | (with_reducible exact Hv) | pstep)
  case hC =>
    simp only [verBC, hashC]
    have e1 : mgfBlocks L n * (501 * cw L n tr) = mgfBlocks L n * (501 * cw L n tr) := rfl
    omega
  case hT => decide

def verifyC (L n tr S : Nat) : Nat := verBC L n tr S + 40 * cw L n tr + 3 * S + 4

theorem BgW_le (r : Nat) : BgW L n tr S r ≤ Bg L n tr 0 S r := by
  simp only [BgW]; split_ifs <;> subst_vars <;> simp [Bg] <;> omega

set_option maxHeartbeats 4000000 in
theorem pc_verify (hn : 0 < n) :
    PC (KT L n e tr) (fun v => WInv L n e y v ∧ R201 v) (fun v => WInv L n e y v ∧ R203 n v)
      (Bg L n tr 0 S) TF TF (verifyC L n tr S) verify := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have s1 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ R201 v)
      (fun v => WInv L n e y v ∧ ∃ l, v.1 201 = .bytes l ∧ v.1 202 = .num l.length)
      (Bg L n tr 0 S) TF TF (16 * cw L n tr + 2 * S) (.op 202 .length [201]) := by
    refine pc_opG (Or.inr (by decide)) (by decide) ?_ ?_ (fun _ _ hB hx => hB.upd' hx) (by plin)
    · exact fun v h hb => (ob_length (J := fun v => WInv L n e y v ∧ R201 v) (by decide)
        (by bnd)) v h hb
    · intro v h _
      obtain ⟨l, hl⟩ := h.2
      exact ⟨h.1.upd (by decide) _, l, by simpa [upd] using hl, by simp [upd, Op.eval, hl]⟩
  have s2 : PC (KT L n e tr) (fun v => WInv L n e y v ∧ ∃ l, v.1 201 = .bytes l ∧ v.1 202 = .num l.length)
      (fun v => WInv L n e y v ∧ R203 n v)
      (Bg L n tr 0 S) TF TF (16 * cw L n tr + S) (.op 203 .lt [cK, 202]) := by
    refine pc_opG (Or.inr (by decide)) (by decide) ?_ ?_ (fun _ _ hB hx => hB.upd' hx) (by plin)
    · exact fun v h hb => (ob_lt (J := fun v => WInv L n e y v ∧ ∃ l, v.1 201 = .bytes l ∧
        v.1 202 = .num l.length) (by bnd)) v h hb
    · intro v h _
      obtain ⟨l, hl, h2⟩ := h.2
      refine ⟨h.1.upd (by decide) _, l, by simpa [upd] using hl, fun h3 => ?_⟩
      have hK : v.1 cK = .num (modulusLength n) := h.1.consts.hK
      simp only [upd, Function.update_self, List.map, Op.eval, hK, h2, toNat_num, cK] at h3
      rcases Nat.lt_or_ge (modulusLength n) l.length with hc | hc
      · simp [hc] at h3
      · exact hc
  have hB := pc_verB (L := L) (e := e) (y := y) (tr := tr) (S := S) hn
  have hB' : PC (KT L n e tr) (fun v => (WInv L n e y v ∧ R203 n v) ∧ v.1 203 = .num 0)
      (WInv L n e y) (Bg L n tr 0 S) TF TF (verBC L n tr S) verBS := by
    refine pc_tabX (pc_pre hB (fun v h => h.1.1) (fun _ h => h)) ?_ ?_
    · intro v h hb r hr
      have hrT : r ∉ TF := fun hm => hr (List.mem_append_left _ hm)
      have h204 : r ≠ 204 := fun e => hr (by simp [e])
      have hbr := hb r hrT
      by_cases h201 : r = 201
      · subst h201
        obtain ⟨l, hl, hk⟩ := h.1.2
        have hk' := hk h.2
        have hb' : bsize (v.1 201) ≤ 8 * S := by simpa [Bg] using hbr
        simp only [hl, bsize] at hb' ⊢
        simp only [BgW, if_true, ↓reduceIte]; omega
      · simp only [BgW, h201, h204, if_false]; exact hbr
    · exact fun r hr => Or.inl ⟨hr, BgW_le r⟩
  have hB'' := pc_frame [201, 203] (R203 n) R203_frame (by decide) hB'
  apply pc_fin
  case h =>
    simp only [Inverter.verify, block_cons₂, block_one]
    apply pc_seq s1
    apply pc_seq s2
    have hC : PC (KT L n e tr) (fun v => (WInv L n e y v ∧ R203 n v) ∧ v.1 203 = .num 0)
        (fun v => WInv L n e y v ∧ R203 n v) (Bg L n tr 0 S) TF TF (verBC L n tr S) verBS :=
      pc_pre hB'' (fun v h => ⟨h, h.1.2⟩) (fun _ h => h)
    exact pc_iteR pc_skip hC
  case hC => simp only [verifyC]; omega
  case hT => decide

theorem size_bytes (l : List UInt8) : (Val.bytes l).size = l.length := rfl

theorem pc_copyJ {K : Nat} {J J' : View → Prop} {B : Nat → Nat} {T : List Nat} {d src S : Nat}
    (hd : d ≠ rTries) (hE : ∀ v, J v → v.1 cEmpty = .bytes [])
    (hs : ∀ v, J v → (v.1 src).size ≤ S)
    (hJ : ∀ v, J v → J' (upd v d (.bytes (v.1 src).toBytes)))
    (hBd : 8 * S ≤ B d) : PC K J J' B T T (2 * S + 1) (.op d .append [src, cEmpty]) := by
  intro v hJ0 hB p hp
  simp only [execC, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  have h1 := hs v hJ0
  have h2 := toBytes_length_le_size (v.1 src)
  have hEv := hE v hJ0
  simp only [cEmpty] at hEv
  refine ⟨?_, ?_, hB.upd' ?_⟩
  · simp only [tries_upd hd, List.map, Op.eval, hEv, toBytes_bytes, List.append_nil, Op.priceOf,
      Op.price,
      linear, List.sum_cons, List.sum_nil, size_bytes, List.length_nil]
    omega
  · simpa [List.map, Op.eval, hEv, toBytes_bytes, List.append_nil] using hJ v hJ0
  · simp only [List.map, Op.eval, hEv, toBytes_bytes, List.append_nil, bsize]
    omega

def JF (L n e y S : Nat) (v : View) : Prop :=
  WInv L n e y v ∧ (v.1 3).size + (v.1 4).size ≤ S

theorem JF_upd {S d : Nat} (hd3 : d ≠ 3) (hd4 : d ≠ 4) (hc : d ∉ constRegs) :
    ∀ v x, JF L n e y S v → JF L n e y S (upd v d x) := fun v x h =>
  ⟨h.1.upd hc x, by simpa [upd, Function.update_of_ne (Ne.symm hd3),
    Function.update_of_ne (Ne.symm hd4)] using h.2⟩

def finishC (L n tr S : Nat) : Nat :=
  verifyC L n tr S + resultC L n tr + 2 * (2 * S + 1)

theorem pc_finish (hn : 0 < n) :
    PC (KT L n e tr) (JF L n e y S) (WInv L n e y) (Bg L n tr 0 S) TF TR (finishC L n tr S)
      finish := by
  have h1 : PC (KT L n e tr) (JF L n e y S) (JF L n e y S) (Bg L n tr 0 S) TF TF (2 * S + 1)
      (copy 200 rIn) :=
    pc_copyJ (by decide) (fun v h => h.1.consts.hEmpty) (fun v h => by have := h.2; simp only [rIn, rOut] at *; omega)
      (fun v h => JF_upd (by decide) (by decide) (by decide) v _ h) (by bg_simp <;> exact le_rfl)
  have h2 : PC (KT L n e tr) (JF L n e y S) (fun v => WInv L n e y v ∧ R201 v) (Bg L n tr 0 S)
      TF TF (2 * S + 1) (copy 201 rOut) :=
    pc_copyJ (by decide) (fun v h => h.1.consts.hEmpty) (fun v h => by have := h.2; simp only [rIn, rOut] at *; omega)
      (fun v h => ⟨h.1.upd (by decide) _, (v.1 rOut).toBytes, by simp [upd]⟩)
      (by bg_simp <;> exact le_rfl)
  have h3 := pc_seq (pc_verify (L := L) (e := e) (y := y) (tr := tr) (S := S) hn)
    (pc_pre (pc_result (L := L) (e := e) (y := y) (tr := tr) (S := S) hn) (fun _ h => h)
      (T := TF) (by decide))
  have h := pc_seq h1 (pc_seq h2 h3)
  simp only [finish, block_cons₂, block_one]
  exact pc_le h (by simp only [finishC]; omega)

theorem finish_hF (hn : 0 < n) : ∀ v msg sig, PInv L n e y tr v →
    ∀ q ∈ support (execC finish (upd (upd v 3 (.bytes msg)) 4 (.bytes sig))),
      q.2 + (2 * (q.1.1 5).size + 2) ≤
        KT L n e tr * (v.1 rTries).toNat +
          (3000 * cw L n tr ^ 3 + 2048 * (mgfBlocks L n + 1) * cw L n tr) +
          55 * (msg.length + sig.length) := by
  intro v msg sig hv q hq
  have hW := cw_pow (L := L) (tr := tr) hn
  set S := msg.length + sig.length with hSdef
  have hJ : JF L n e y S (upd (upd v 3 (.bytes msg)) 4 (.bytes sig)) := by
    refine ⟨(hv.1.upd (by decide) _).upd (by decide) _, ?_⟩
    simp [upd, Val.size, S]
  have hB : BndX (Bg L n tr 0 S) TF (upd (upd v 3 (.bytes msg)) 4 (.bytes sig)) := by
    intro r hr
    simp only [TF, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [upd, Function.update_of_ne hr.2.1, Function.update_of_ne hr.1]
    exact (hv.2 r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2])).trans
      (Bg_mono le_rfl (Nat.zero_le _) r)
  have H := pc_finish (L := L) (e := e) (y := y) (tr := tr) (S := S) hn _ hJ hB q hq
  have ht : triesOf (upd (upd v 3 (.bytes msg)) 4 (.bytes sig)) = (v.1 rTries).toNat := by
    rw [tries_upd (by decide), tries_upd (by decide)]
  have H1 := H.1
  have h5 : (q.1.1 5).size ≤ cw L n tr := by
    have := H.2.2 5 (by decide)
    rw [bg_5] at this
    rw [size_eq_bsize]
    simp only [cw, Spec.ceilDiv] at this ⊢
    omega
  rw [ht] at H1
  simp only [finishC, verifyC, verBC, resultC, bigC, ibfC, ibC] at H1
  have hp : cw L n tr ^ 3 = cw L n tr * cw L n tr * cw L n tr := by ring
  rw [hp]
  generalize cw L n tr = W at *
  generalize mgfBlocks L n = N at *
  have e1 : 2048 * (N + 1) * W = 2048 * (N * W) + 2048 * W := by ring
  have e2 : N * (240 * W) = 240 * (N * W) := by ring
  have e3 : N * (501 * W) = 501 * (N * W) := by ring
  have e4 : 81 * W ≤ W * W * W := by nlinarith
  rw [e1]
  rw [e2, e3] at H1
  omega

end RsaPss.Proofs.Mach
