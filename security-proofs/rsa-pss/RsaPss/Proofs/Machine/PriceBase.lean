module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Cost
import RsaPss.Proofs.Machine.Tactic
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Machine.PriceSize
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import IntegerEncodingTheorems
import all IntegerEncoding
import all RsaVerify
import all CeilDiv

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

def BndX (B : Nat → Nat) (T : List Nat) (v : View) : Prop := ∀ r, r ∉ T → bsize (v.1 r) ≤ B r

abbrev triesOf (v : View) : Nat := (v.1 rTries).toNat

def PC (K : Nat) (J J' : View → Prop) (B : Nat → Nat) (T T' : List Nat) (C : Nat) (st : Stmt) :
    Prop :=
  ∀ v, J v → BndX B T v → ∀ p ∈ support (execC st v),
    p.2 + K * triesOf p.1 ≤ K * triesOf v + C ∧ J' p.1 ∧ BndX B T' p.1

variable {K : Nat} {J J' J'' : View → Prop} {B : Nat → Nat} {T T' T'' : List Nat} {C C' : Nat}

theorem BndX.upd {v : View} (h : BndX B T v) {d : Nat} {x : Val} (hx : bsize x ≤ B d) :
    BndX B (T.erase d) (Mach.upd v d x) := by
  intro r hr
  by_cases hrd : r = d
  · subst hrd; simpa [Mach.upd] using hx
  · simp only [Mach.upd, Function.update_of_ne hrd]
    exact h r fun hm => hr ((List.mem_erase_of_ne hrd).2 hm)

theorem BndX.upd' {v : View} (h : BndX B T v) {d : Nat} {x : Val} (hx : bsize x ≤ B d) :
    BndX B T (Mach.upd v d x) := by
  intro r hr
  by_cases hrd : r = d
  · subst hrd; simpa [Mach.upd] using hx
  · simp only [Mach.upd, Function.update_of_ne hrd]; exact h r hr

theorem BndX.mono {v : View} {B' : Nat → Nat} (h : BndX B T v) (hB : ∀ r, B r ≤ B' r)
    (hT : ∀ r, r ∈ T → r ∈ T') : BndX B' T' v :=
  fun r hr => (h r fun hm => hr (hT r hm)).trans (hB r)

theorem BndX.bits {v : View} (h : BndX B T v) {r : Nat} (hr : r ∉ T) :
    Spec.Modarith.bits (v.1 r).toNat ≤ B r :=
  (size_toNat_le _).trans (h r hr)

theorem BndX.len {v : View} (h : BndX B T v) {r : Nat} (hr : r ∉ T) :
    8 * (v.1 r).toBytes.length ≤ B r :=
  (length_toBytes_le _).trans (h r hr)

theorem BndX.size {v : View} (h : BndX B T v) {r : Nat} (hr : r ∉ T) :
    (v.1 r).size ≤ (B r + 7) / 8 := by
  rw [size_eq_bsize]; have := h r hr; omega

theorem execC_frame {st : Stmt} {v : View} {q : View × Nat} (hq : q ∈ support (execC st v)) :
    (∀ r ∉ writes st, q.1.1 r = v.1 r) ∧ (∀ t ∉ inserts st, q.1.2 t = v.2 t) := by
  refine execR_frame st v q.1 ?_
  rw [← execC_view, support_map]; exact ⟨q, hq, rfl⟩

theorem sum_le_of_forall₂ : ∀ {l l' : List Nat}, List.Forall₂ (· ≤ ·) l l' → l.sum ≤ l'.sum
  | _, _, .nil => le_rfl
  | _, _, .cons h hl => by simp only [List.sum_cons]; exact Nat.add_le_add h (sum_le_of_forall₂ hl)

theorem linear_mono {l l' : List Nat} {o o' : Nat} (hl : List.Forall₂ (· ≤ ·) l l') (ho : o ≤ o') :
    linear l o ≤ linear l' o' := by
  unfold linear; have := sum_le_of_forall₂ hl; omega

theorem price_mono (op : Op) {l l' : List Nat} {o o' : Nat} (hl : List.Forall₂ (· ≤ ·) l l')
    (ho : o ≤ o') : op.price l o ≤ op.price l' o' := by
  have hlin := linear_mono hl ho
  rcases hl with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, hl⟩⟩⟩
  · cases op <;> exact hlin
  · cases op <;> first | exact hlin | (simp only [Op.price, Machine.Lib.bitsCost]; gcongr)
  · cases op <;> first
      | exact hlin
      | exact Nat.mul_le_mul (Nat.add_le_add_right h1 1) (Nat.add_le_add_right h2 1)
      | (simp only [Op.price, Machine.Lib.gcdCost, Machine.Lib.modInvCost, clearTopCost]; gcongr)
  · rcases hl with _ | ⟨h4, hl⟩
    · cases op <;> exact hlin
    · cases op <;> exact hlin

def _root_.RsaPss.PM.Op.priceT : Op → List Nat → List Nat → Nat → Nat
  | .powMod, [a, b, m], [_, bb, _], _ => Machine.Lib.powModBitsCost a b bb m + m + 4
  | .mulPowMod, [c, a, b, m], [_, _, bb, _], _ => MulPow.mulPowCost c a b bb bb m + m + 4
  | o, ins, _, out => o.price ins out

theorem priceOf_eq (o : Op) (ins : List Val) (h : ¬(o = .powMod ∧ ins.length = 3))
    (h' : ¬(o = .mulPowMod ∧ ins.length = 4)) :
    o.priceOf ins = o.price (ins.map Val.size) (o.eval ins).size := by
  unfold Op.priceOf; split
  · simp at h
  · simp at h'
  · rfl

theorem priceT_eq (o : Op) (ins bs : List Nat) (out : Nat)
    (h : ¬(o = .powMod ∧ ins.length = 3 ∧ bs.length = 3))
    (h' : ¬(o = .mulPowMod ∧ ins.length = 4 ∧ bs.length = 4)) :
    o.priceT ins bs out = o.price ins out := by
  unfold Op.priceT; split
  · simp at h
  · simp at h'
  · rfl

theorem sizes_le {v : View} (h : BndX B T v) :
    ∀ (args : List Nat), (∀ r ∈ args, r ∉ T) →
      List.Forall₂ (· ≤ ·) ((args.map v.1).map Val.size) (args.map fun r => (B r + 7) / 8)
  | [], _ => .nil
  | r :: rest, ha => .cons (h.size (ha r (by simp)))
      (sizes_le h rest fun r' hr' => ha r' (by simp [hr']))

theorem priceOf_le {v : View} (h : BndX B T v) (o : Op) (args : List Nat) (hargs : ∀ r ∈ args, r ∉ T)
    {out : Nat} (hout : (o.eval (args.map v.1)).size ≤ out) :
    o.priceOf (args.map v.1) ≤ o.priceT (args.map fun r => (B r + 7) / 8) (args.map B) out := by
  by_cases hp : o = .powMod ∧ args.length = 3
  · obtain ⟨rfl, hl⟩ := hp
    match args, hl with
    | [a, b, m], _ =>
      have ha := h.size (hargs a (by simp))
      have hb := h.size (hargs b (by simp))
      have hm := h.size (hargs m (by simp))
      have hbb := h.bits (hargs b (by simp))
      simp only [List.map, Op.priceOf, Op.priceT, Machine.Lib.powModBitsCost]
      gcongr
  by_cases hp' : o = .mulPowMod ∧ args.length = 4
  · obtain ⟨rfl, hl⟩ := hp'
    match args, hl with
    | [c, a, b, m], _ =>
      have hc := h.size (hargs c (by simp))
      have ha := h.size (hargs a (by simp))
      have hb := h.size (hargs b (by simp))
      have hm := h.size (hargs m (by simp))
      have hbb := h.bits (hargs b (by simp))
      simp only [List.map, Op.priceOf, Op.priceT]
      have := MulPow.mulPowCost_le hc ha hb hbb (MulPow.popc_le_bits _) hm
      omega
  · rw [priceOf_eq o (args.map v.1) (by simpa [List.length_map] using hp)
        (by simpa [List.length_map] using hp'),
      priceT_eq o (args.map fun r => (B r + 7) / 8) (args.map B) out
        (by simp only [List.length_map]; tauto) (by simp only [List.length_map]; tauto)]
    exact price_mono o (sizes_le h args hargs) hout

theorem mem_support_sampleNat {m x : Nat} (h : x ∈ support (sampleNat m)) : x ≤ m - 1 := by
  simp only [sampleNat, support_map, Set.mem_image] at h
  obtain ⟨y, -, rfl⟩ := h
  have := y.isLt; omega

theorem length_of_mem_sampleList {k : Nat} {u : List UInt8} (h : u ∈ support (sampleList k)) :
    u.length = k := by
  simp only [sampleList, support_map, Set.mem_image] at h
  obtain ⟨w, -, rfl⟩ := h
  simp

theorem block_cons₂ (s t : Stmt) (rest : List Stmt) :
    block (s :: t :: rest) = .seq s (block (t :: rest)) := rfl

theorem block_one (s : Stmt) : block [s] = s := rfl

theorem notin1 {T T0 : List Nat} (hT : ∀ r ∈ T, r ∈ T0) {r : Nat} (h : r ∉ T0) : r ∉ T :=
  fun hm => h (hT r hm)

theorem notin_of {T T0 : List Nat} (hT : ∀ r ∈ T, r ∈ T0) {args : List Nat}
    (h : ∀ r ∈ args, r ∉ T0) : ∀ r ∈ args, r ∉ T :=
  fun r hr hm => h r hr (hT r hm)

theorem pc_le (h : PC K J J' B T T' C st) (hC : C ≤ C') : PC K J J' B T T' C' st :=
  fun v hJ hB p hp => let H := h v hJ hB p hp; ⟨by omega, H.2⟩

theorem pc_post (h : PC K J J'' B T T'' C st) (hJ : ∀ v, J'' v → J' v)
    (hT : ∀ r, r ∈ T'' → r ∈ T') : PC K J J' B T T' C st :=
  fun v hJ0 hB p hp => let H := h v hJ0 hB p hp; ⟨H.1, hJ _ H.2.1, H.2.2.mono (fun _ => le_rfl) hT⟩

theorem pc_pre (h : PC K J'' J' B T'' T' C st) (hJ : ∀ v, J v → J'' v)
    (hT : ∀ r, r ∈ T → r ∈ T'') : PC K J J' B T T' C st :=
  fun v hJ0 hB p hp => h v (hJ v hJ0) (hB.mono (fun _ => le_rfl) hT) p hp

theorem pc_fin (h : PC K J J' B T T'' C st) (hC : C ≤ C')
    (hT : ∀ r, r ∈ T'' → r ∈ T') : PC K J J' B T T' C' st :=
  pc_post (pc_le h hC) (fun _ h => h) hT

theorem pc_lift {T0 : List Nat} (h : PC K J J' B T0 T0 C st) (hw : ∀ r ∈ T0, r ∉ writes st)
    (hT : ∀ r ∈ T, r ∈ T0) : PC K J J' B T T C st := by
  intro v hJ hB p hp
  have H := h v hJ (hB.mono (fun _ => le_rfl) hT) p hp
  refine ⟨H.1, H.2.1, fun r hr => ?_⟩
  by_cases h0 : r ∈ T0
  · rw [(execC_frame hp).1 r (hw r h0)]; exact hB r hr
  · exact H.2.2 r h0

theorem pc_skip : PC K J J B T T 1 .skip := by
  intro v hJ hB p hp
  simp only [execC, support_pure, Set.mem_singleton_iff] at hp
  subst hp; exact ⟨by simp only; omega, hJ, hB⟩

theorem pc_seq {a b : Stmt} {Ja : View → Prop} {Ta : List Nat} {Ca Cb : Nat}
    (ha : PC K J Ja B T Ta Ca a) (hb : PC K Ja J' B Ta T' Cb b) :
    PC K J J' B T T' (Ca + Cb) (.seq a b) := by
  intro v hJ hB p hp
  simp only [execC, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨q₁, h₁, q₂, h₂, rfl⟩ := hp
  have H1 := ha v hJ hB q₁ h₁
  have H2 := hb q₁.1 H1.2.1 H1.2.2 q₂ h₂
  exact ⟨by simp only at H1 H2 ⊢; omega, H2.2⟩

theorem pc_seqJ {a b : Stmt} {Ca Cb : Nat}
    (ha : PC K J J B T T Ca a) (hb : PC K J J' B T T' Cb b) :
    PC K J J' B T T' (Ca + Cb) (.seq a b) := pc_seq ha hb

theorem pc_ite {c : Nat} {a b : Stmt} {Ta Tb : List Nat} {Ca Cb : Nat}
    (ha : PC K J J' B T Ta Ca a) (hb : PC K J J' B T Tb Cb b) :
    PC K J J' B T (Ta ++ Tb) (Ca + Cb + 1) (.ite c a b) := by
  intro v hJ hB p hp
  simp only [execC, support_map, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  split at hq
  · have H := ha v hJ hB q hq
    exact ⟨by simp only at H ⊢; omega, H.2.1,
      H.2.2.mono (fun _ => le_rfl) fun r hr => List.mem_append_left _ hr⟩
  · have H := hb v hJ hB q hq
    exact ⟨by simp only at H ⊢; omega, H.2.1,
      H.2.2.mono (fun _ => le_rfl) fun r hr => List.mem_append_right _ hr⟩

theorem pc_iteM {c : Nat} {a b : Stmt} {Ta Tb : List Nat} {Ca Cb : Nat}
    (ha : PC K J J' B T Ta Ca a) (hb : PC K J J' B T Tb Cb b) :
    PC K J J' B T (Ta ++ Tb) (max Ca Cb + 1) (.ite c a b) := by
  intro v hJ hB p hp
  simp only [execC, support_map, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  split at hq
  · have H := ha v hJ hB q hq
    exact ⟨by simp only at H ⊢; omega, H.2.1,
      H.2.2.mono (fun _ => le_rfl) fun r hr => List.mem_append_left _ hr⟩
  · have H := hb v hJ hB q hq
    exact ⟨by simp only at H ⊢; omega, H.2.1,
      H.2.2.mono (fun _ => le_rfl) fun r hr => List.mem_append_right _ hr⟩

theorem pc_ite_false {c : Nat} {a b : Stmt} (hc : ∀ v, J v → v.1 c = .num 0)
    (hb : PC K J J' B T T' C b) : PC K J J' B T T' (C + 1) (.ite c a b) := by
  intro v hJ hB p hp
  simp only [execC, support_map, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [if_neg (by simp [hc v hJ])] at hq
  have H := hb v hJ hB q hq
  exact ⟨by simp only at H ⊢; omega, H.2⟩

theorem pc_opG {d : Nat} {o : Op} {args : List Nat} {T' : List Nat}
    (hK : K = 0 ∨ d ≠ rTries) (hargs : ∀ r ∈ args, r ∉ T)
    (hv : ∀ v, J v → BndX B T v → bsize (o.eval (args.map v.1)) ≤ B d)
    (hJ : ∀ v, J v → BndX B T v → J' (upd v d (o.eval (args.map v.1))))
    (hT : ∀ v x, BndX B T v → bsize x ≤ B d → BndX B T' (upd v d x))
    (hC : o.priceT (args.map fun r => (B r + 7) / 8) (args.map B) ((B d + 7) / 8) ≤ C) :
    PC K J J' B T T' C (.op d o args) := by
  intro v hJ0 hB p hp
  simp only [execC, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  have hx := hv v hJ0 hB
  refine ⟨?_, hJ v hJ0 hB, hT v _ hB hx⟩
  have hp := priceOf_le hB o args hargs
    (show (o.eval (args.map v.1)).size ≤ (B d + 7) / 8 by rw [size_eq_bsize]; omega)
  have ht : triesOf (upd v d (o.eval (args.map v.1))) = triesOf v ∨ K = 0 := by
    rcases hK with h | h
    · exact Or.inr h
    · left; simp [triesOf, Mach.upd, Function.update_of_ne h.symm]
  rcases ht with ht | ht
  · simp only at ht ⊢; rw [ht]; omega
  · subst ht; simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add]; omega

theorem pc_opV {d : Nat} {o : Op} {args : List Nat} {T' : List Nat}
    (hK : K = 0 ∨ d ≠ rTries)
    (hv : ∀ v, J v → BndX B T v → bsize (o.eval (args.map v.1)) ≤ B d)
    (hJ : ∀ v, J v → BndX B T v → J' (upd v d (o.eval (args.map v.1))))
    (hT : ∀ v x, BndX B T v → bsize x ≤ B d → BndX B T' (upd v d x))
    (hC : ∀ v, J v → BndX B T v → o.priceOf (args.map v.1) ≤ C) :
    PC K J J' B T T' C (.op d o args) := by
  intro v hJ0 hB p hp
  simp only [execC, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  have hx := hv v hJ0 hB
  refine ⟨?_, hJ v hJ0 hB, hT v _ hB hx⟩
  have hp := hC v hJ0 hB
  have ht : triesOf (upd v d (o.eval (args.map v.1))) = triesOf v ∨ K = 0 := by
    rcases hK with h | h
    · exact Or.inr h
    · left; simp [triesOf, Mach.upd, Function.update_of_ne h.symm]
  rcases ht with ht | ht
  · simp only at ht ⊢; rw [ht]; omega
  · subst ht; simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add]; omega

theorem pc_frame {st : Stmt} (R : List Nat) (P : View → Prop)
    (hP : ∀ v w, (∀ r ∈ R, w.1 r = v.1 r) → P v → P w) (hR : ∀ r ∈ R, r ∉ writes st)
    (h : PC K J J' B T T' C st) : PC K (fun v => J v ∧ P v) (fun v => J' v ∧ P v) B T T' C st := by
  intro v hJ hB p hp
  have H := h v hJ.1 hB p hp
  exact ⟨H.1, ⟨H.2.1, hP v p.1 (fun r hr => (execC_frame hp).1 r (hR r hr)) hJ.2⟩, H.2.2⟩

theorem pc_op {d : Nat} {o : Op} {args : List Nat}
    (hd : d ∉ T) (hK : K = 0 ∨ d ≠ rTries) (hargs : ∀ r ∈ args, r ∉ T)
    (hJ : ∀ v x, J v → J (upd v d x))
    (hC : o.priceT (args.map fun r => (B r + 7) / 8) (args.map B) ((B d + 7) / 8) ≤ C)
    (hv : ∀ v, J v → BndX B T v → bsize (o.eval (args.map v.1)) ≤ B d) :
    PC K J J B T T C (.op d o args) :=
  pc_opG hK hargs hv (fun v _ _ => hJ v _ ‹_›) (fun _ _ hB hx => hB.upd' hx) hC

theorem pc_opE {d : Nat} {o : Op} {args : List Nat}
    (hK : K = 0 ∨ d ≠ rTries) (hargs : ∀ r ∈ args, r ∉ T)
    (hJ : ∀ v x, J v → J (upd v d x))
    (hC : o.priceT (args.map fun r => (B r + 7) / 8) (args.map B) ((B d + 7) / 8) ≤ C)
    (hv : ∀ v, J v → BndX B T v → bsize (o.eval (args.map v.1)) ≤ B d) :
    PC K J J B T (T.erase d) C (.op d o args) :=
  pc_opG hK hargs hv (fun v _ _ => hJ v _ ‹_›) (fun _ _ hB hx => hB.upd hx) hC

theorem tries_upd {v : View} {d : Nat} (hd : d ≠ rTries) (x : Val) :
    triesOf (upd v d x) = triesOf v := by
  simp [triesOf, Mach.upd, Function.update_of_ne hd.symm]

theorem pc_const {d : Nat} {x : Val} (hd : d ∉ T) (hK : d ≠ rTries)
    (hJ : ∀ v, J v → J (upd v d x)) (hx : bsize x ≤ B d) (hC : x.size + 1 ≤ C) :
    PC K J J B T T C (.const d x) := by
  intro v hJ0 hB p hp
  simp only [execC, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  refine ⟨?_, hJ v hJ0, hB.upd' hx⟩
  simp only [tries_upd hK, linear, List.sum_nil]; omega

theorem pc_sample {d b : Nat} (hd : d ∉ T) (hK : d ≠ rTries) (hb : b ∉ T)
    (hJ : ∀ v x, J v → J (upd v d x))
    (hv : ∀ v, J v → BndX B T v → ∀ x, x ≤ (v.1 b).toNat - 1 → Spec.Modarith.bits x ≤ B d)
    (hC : (B b + 7) / 8 + (B d + 7) / 8 + 1 ≤ C) :
    PC K J J B T T C (.sample d b) := by
  intro v hJ0 hB p hp
  simp only [execC, support_map, Set.mem_image] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  have h1 := hv v hJ0 hB x (mem_support_sampleNat hx)
  refine ⟨?_, hJ v _ hJ0, hB.upd' (x := .num x) h1⟩
  have h2 := hB.size hb
  have h3 : (Val.num x).size ≤ (B d + 7) / 8 := by rw [size_eq_bsize]; simp only [bsize]; omega
  simp only [tries_upd hK, linear, List.sum_cons, List.sum_nil]; omega

theorem pc_sampleBytes {d k : Nat} (hd : d ∉ T) (hK : d ≠ rTries) (hk : k ∉ T)
    (hJ : ∀ v x, J v → J (upd v d x))
    (hv : ∀ v, J v → BndX B T v → 8 * (v.1 k).toNat ≤ B d)
    (hC : 20 * ((B k + 7) / 8 + (B d + 7) / 8 + 2) ≤ C) :
    PC K J J B T T C (.sampleBytes d k) := by
  intro v hJ0 hB p hp
  simp only [execC, support_map, Set.mem_image] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  have hl := length_of_mem_sampleList hu
  have h1 : bsize (Val.bytes u) ≤ B d := by simp only [bsize, hl]; exact hv v hJ0 hB
  refine ⟨?_, hJ v _ hJ0, hB.upd' h1⟩
  have h2 := hB.size hk
  have h3 : (v.1 k).toNat ≤ (B d + 7) / 8 := by have := hv v hJ0 hB; omega
  simp only [tries_upd hK, Machine.Lib.sampleBytesCost]; omega

theorem pc_lookup {d t k : Nat} (hd : d ∉ T) (hK : d ≠ rTries) (hk : k ∉ T)
    (hJ : ∀ v x, J v → J (upd v d x))
    (hv : ∀ v, J v → BndX B T v → bsize (lookVal v t k) ≤ B d)
    (hC : 3 * ((B k + 7) / 8 + (B d + 7) / 8 + 1) ≤ C) :
    PC K J J B T T C (.lookup d t k) := by
  intro v hJ0 hB p hp
  simp only [execC, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  have h1 := hv v hJ0 hB
  refine ⟨?_, hJ v _ hJ0, hB.upd' h1⟩
  have h2 := hB.size hk
  have h3 : (lookVal v t k).size ≤ (B d + 7) / 8 := by rw [size_eq_bsize]; omega
  simp only [tries_upd hK, linear, List.sum_cons, List.sum_nil]; omega

theorem pc_insert {t k x : Nat} (hk : k ∉ T) (hx : x ∉ T)
    (hJ : ∀ v, J v → BndX B T v → J (ins v t (v.1 k).toBytes (v.1 x).toBytes))
    (hC : 5 * ((B k + 7) / 8 + (B x + 7) / 8 + 1) + 10 ≤ C) :
    PC K J J B T T C (.insert t k x) := by
  intro v hJ0 hB p hp
  simp only [execC, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  refine ⟨?_, hJ v hJ0 hB, fun r hr => by simpa [ins] using hB r hr⟩
  have h2 := hB.size hk
  have h3 := hB.size hx
  have : triesOf (ins v t (v.1 k).toBytes (v.1 x).toBytes) = triesOf v := rfl
  simp only [this, linear, List.sum_cons, List.sum_nil]; omega

theorem pc_loop {f c : Nat} {body : Stmt} {N Cb : Nat} (hf : ∀ v, J v → (v.1 f).toNat ≤ N)
    (hb : PC K J J B T T Cb body) : PC K J J B T T (N * (Cb + 1) + 2) (.loop f c body) := by
  have key : ∀ k v, J v → BndX B T v → ∀ p ∈ support (loopC c (execC body) k v),
      p.2 + K * triesOf p.1 ≤ K * triesOf v + k * (Cb + 1) + 1 ∧ J p.1 ∧ BndX B T p.1 := by
    intro k
    induction k with
    | zero =>
      intro v hJ hB p hp
      simp only [loopC, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨by simp, hJ, hB⟩
    | succ k ih =>
      intro v hJ hB p hp
      simp only [loopC] at hp
      split at hp
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        obtain ⟨q₁, h₁, q₂, h₂, rfl⟩ := hp
        have H1 := hb v hJ hB q₁ h₁
        have H2 := ih q₁.1 H1.2.1 H1.2.2 q₂ h₂
        refine ⟨?_, H2.2⟩
        simp only at H1 H2 ⊢
        rw [Nat.succ_mul]; omega
      · simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp; exact ⟨by simp only; omega, hJ, hB⟩
  intro v hJ hB p hp
  simp only [execC, support_map, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have H := key _ v hJ hB q hq
  have hN := Nat.mul_le_mul_right (Cb + 1) (hf v hJ)
  exact ⟨by simp only at H ⊢; omega, H.2⟩

theorem pc_loopI {f c : Nat} {body : Stmt} {N Cb : Nat} (Jk : Nat → View → Prop)
    (h0 : ∀ v, J v → Jk N v ∧ (v.1 f).toNat = N) (hb : ∀ k, PC K (Jk (k + 1)) (Jk k) B T T Cb body)
    (hJ : ∀ k v, Jk k v → J' v) : PC K J J' B T T (N * (Cb + 1) + 2) (.loop f c body) := by
  have key : ∀ k v, Jk k v → BndX B T v → ∀ p ∈ support (loopC c (execC body) k v),
      p.2 + K * triesOf p.1 ≤ K * triesOf v + k * (Cb + 1) + 1 ∧ J' p.1 ∧ BndX B T p.1 := by
    intro k
    induction k with
    | zero =>
      intro v hJ0 hB p hp
      simp only [loopC, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨by simp only; omega, hJ 0 v hJ0, hB⟩
    | succ k ih =>
      intro v hJ0 hB p hp
      simp only [loopC] at hp
      split at hp
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        obtain ⟨q₁, h₁, q₂, h₂, rfl⟩ := hp
        have H1 := hb k v hJ0 hB q₁ h₁
        have H2 := ih q₁.1 H1.2.1 H1.2.2 q₂ h₂
        refine ⟨?_, H2.2⟩
        simp only at H1 H2 ⊢
        rw [Nat.succ_mul]; omega
      · simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp; exact ⟨by simp only; omega, hJ _ v hJ0, hB⟩
  intro v hJ0 hB p hp
  simp only [execC, support_map, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨hJN, hfN⟩ := h0 v hJ0
  rw [hfN] at hq
  have H := key _ v hJN hB q hq
  exact ⟨by simp only at H ⊢; omega, H.2⟩

theorem prod_le {a b x y : Nat} (ha : a + 1 ≤ x) (hb : b + 1 ≤ y) : (a + 1) * (b + 1) ≤ x * y :=
  Nat.mul_le_mul ha hb

theorem powMod_le {a b m o W x : Nat} (ha : a + 1 ≤ x) (hb : b + 1 ≤ 2 * W) (hm : m + 1 ≤ W)
    (ho : o ≤ W) :
    (a + 1) * (m + 1) + (b + 1) * (m + 1) ^ 2 + o ^ 2 ≤ x * W + 2 * (W * W * W) + W * W := by
  have e1 := Nat.mul_le_mul ha hm
  have e2 := Nat.pow_le_pow_left hm 2
  have e3 := Nat.mul_le_mul hb e2
  have e4 := Nat.pow_le_pow_left ho 2
  have : (2 * W) * W ^ 2 = 2 * (W * W * W) := by ring
  have : W ^ 2 = W * W := by ring
  omega

theorem pc_tab {J J' : View → Prop} {B' : Nat → Nat} {T₁ T₁' T' : List Nat} {st : Stmt}
    (h : PC K J J' B' T₁ T₁' C st) (hin : ∀ r, r ∉ T₁ → r ∉ T ∧ B r ≤ B' r)
    (hout : ∀ r, r ∉ T' → r ∉ T₁' ∧ B' r ≤ B r) : PC K J J' B T T' C st := by
  intro v hJ hB p hp
  have H := h v hJ (fun r hr => (hB r (hin r hr).1).trans (hin r hr).2) p hp
  exact ⟨H.1, H.2.1, fun r hr => (H.2.2 r (hout r hr).1).trans (hout r hr).2⟩


theorem pc_iteR {c : Nat} {a b : Stmt} {Ta Tb : List Nat} {Ca Cb : Nat}
    (ha : PC K J J' B T Ta Ca a) (hb : PC K (fun v => J v ∧ v.1 c = .num 0) J' B T Tb Cb b) :
    PC K J J' B T (Ta ++ Tb) (max Ca Cb + 1) (.ite c a b) := by
  intro v hJ hB p hp
  simp only [execC, support_map, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  split at hq
  · have H := ha v hJ hB q hq
    exact ⟨by simp only at H ⊢; omega, H.2.1,
      H.2.2.mono (fun _ => le_rfl) fun r hr => List.mem_append_left _ hr⟩
  · rename_i hc
    have H := hb v ⟨hJ, by simpa using hc⟩ hB q hq
    exact ⟨by simp only at H ⊢; omega, H.2.1,
      H.2.2.mono (fun _ => le_rfl) fun r hr => List.mem_append_right _ hr⟩

theorem pc_tabX {J J' : View → Prop} {B' : Nat → Nat} {T₁ T₁' T' : List Nat} {st : Stmt}
    (h : PC K J J' B' T₁ T₁' C st) (hin : ∀ v, J v → BndX B T v → BndX B' T₁ v)
    (hout : ∀ r, r ∉ T' → (r ∉ T₁' ∧ B' r ≤ B r) ∨ (r ∉ writes st ∧ r ∉ T)) :
    PC K J J' B T T' C st := by
  intro v hJ hB p hp
  have H := h v hJ (hin v hJ hB) p hp
  refine ⟨H.1, H.2.1, fun r hr => ?_⟩
  rcases hout r hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (H.2.2 r h1).trans h2
  · rw [(execC_frame hp).1 r h1]; exact hB r h2

theorem pc_tabF {J J' : View → Prop} {B' : Nat → Nat} {T' : List Nat} {st : Stmt} (D : List Nat)
    (h : PC K J J' B' T T' C st) (hD : ∀ r ∈ D, r ∉ writes st) (hle : ∀ r, B r ≤ B' r)
    (heq : ∀ r, r ∉ D → B' r ≤ B r) (hDT : ∀ r ∈ D, r ∉ T' → r ∉ T) :
    PC K J J' B T T' C st := by
  intro v hJ hB p hp
  have H := h v hJ (hB.mono hle (fun _ h => h)) p hp
  refine ⟨H.1, H.2.1, fun r hr => ?_⟩
  by_cases hr' : r ∈ D
  · rw [(execC_frame hp).1 r (hD r hr')]; exact hB r (hDT r hr' hr)
  · exact (H.2.2 r hr).trans (heq r hr')

end RsaPss.Proofs.Mach
