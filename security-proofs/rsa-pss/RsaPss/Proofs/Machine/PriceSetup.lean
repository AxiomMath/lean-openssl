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

variable {J : View → Prop} {B : Nat → Nat} {T : List Nat} {C : Nat}

theorem pc_const0 {d : Nat} {x : Val} (hd : d ∉ T) (hJ : ∀ v, J v → J (upd v d x))
    (hx : bsize x ≤ B d) (hC : x.size + 1 ≤ C) : PC 0 J J B T T C (.const d x) := by
  intro v hJ0 hB p hp
  simp only [execC, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  refine ⟨?_, hJ v hJ0, hB.upd' hx⟩
  simp only [linear, List.sum_nil, Nat.zero_mul, Nat.add_zero]; omega

def JL (L : Nat) (v : View) : Prop := (v.1 cL).toNat ≤ L

theorem JL_upd {L d : Nat} (hd : d ≠ cL) : ∀ v x, JL L v → JL L (upd v d x) := fun v x h => by
  unfold JL at *; simpa [upd, Function.update_of_ne (Ne.symm hd)] using h

theorem JL_upd' {L d : Nat} {x : Val} (hd : d ≠ cL) : ∀ v, JL L v → JL L (upd v d x) :=
  fun v h => JL_upd hd v x h

theorem JL_cL {L : Nat} : ∀ v, JL L v → JL L (upd v cL (.num L)) := fun v _ => by
  simp [JL, upd]

macro "jl" : tactic => `(tactic| first
  | exact JL_upd (by decide)
  | exact JL_upd' (by decide)
  | exact JL_cL)

set_option hygiene false in
macro "pstepSet" : tactic => `(tactic| first
  | with_reducible apply pc_seqJ
  | ((with_reducible refine pc_op (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first
        | nt
        | hk
        | jl
        | ((with_reducible apply ob_i2osp_c); intro v hv; simp only [JL, cL] at hv; bg_simp; omega)
        | ob
        | plin)
  | ((with_reducible refine pc_op (C := 4 * (cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first
        | nt
        | hk
        | jl
        | ob
        | pprod)
  | ((with_reducible refine pc_const0 (C := 16 * cw L n tr) ?_ ?_ ?_ ?_) <;>
      first
        | nt
        | jl
        | (simp only [bsize]; bg_simp; decide)
        | (simp only [Val.size]; decide)
        | (simp only [bsize, List.length_cons, List.length_nil, List.length_replicate]; bnd)
        | (simp only [Val.size, List.length_cons, List.length_nil, List.length_replicate]; bnd)
        | (simp only [bsize]; bg_simp; exact le_rfl)
        | (simp only [bsize]; exact (bits_le_self _).trans (by bnd))
        | exact le_trans (Nat.add_le_add_right (show Val.size _ ≤ 8 by decide) 1) (by bnd)
        | exact le_trans (Nat.add_le_add_right (size_num_le _) 1) (by bnd))
  | pmacs jl)

theorem pc_constG {J' : View → Prop} {d : Nat} {x : Val} (hd : d ∉ T)
    (hJ : ∀ v, J v → J' (upd v d x)) (hx : bsize x ≤ B d) (hC : x.size + 1 ≤ C) :
    PC 0 J J' B T T C (.const d x) := by
  intro v hJ0 hB p hp
  simp only [execC, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  refine ⟨?_, hJ v hJ0, hB.upd' hx⟩
  simp only [linear, List.sum_nil, Nat.zero_mul, Nat.add_zero]; omega

def JV (L n : Nat) (v : View) : Prop :=
  JL L v ∧ v.1 rN = .num n ∧ v.1 c0 = .num 0 ∧ v.1 c1 = .num 1 ∧ v.1 c2 = .num 2

theorem JV_upd {L n d : Nat} (h1 : d ≠ cL) (h2 : d ≠ rN) (h3 : d ≠ c0) (h4 : d ≠ c1)
    (h5 : d ≠ c2) : ∀ v x, JV L n v → JV L n (upd v d x) := by
  intro v x h
  obtain ⟨a, b, c, d', e'⟩ := h
  refine ⟨JL_upd h1 v x a, ?_, ?_, ?_, ?_⟩ <;> simp only [upd] <;>
    first
      | (rw [Function.update_of_ne (Ne.symm h2)]; exact b)
      | (rw [Function.update_of_ne (Ne.symm h3)]; exact c)
      | (rw [Function.update_of_ne (Ne.symm h4)]; exact d')
      | (rw [Function.update_of_ne (Ne.symm h5)]; exact e')

theorem JV_upd' {L n d : Nat} {x : Val} (h1 : d ≠ cL) (h2 : d ≠ rN) (h3 : d ≠ c0)
    (h4 : d ≠ c1) (h5 : d ≠ c2) : ∀ v, JV L n v → JV L n (upd v d x) :=
  fun v h => JV_upd h1 h2 h3 h4 h5 v x h

theorem JV_cL {L n : Nat} : ∀ v, JV L n v → JV L n (upd v cL (.num L)) := fun v h =>
  ⟨JL_cL v h.1, by simpa [upd] using h.2⟩

macro "jv" : tactic => `(tactic| first
  | exact JV_upd (by decide) (by decide) (by decide) (by decide) (by decide)
  | exact JV_upd' (by decide) (by decide) (by decide) (by decide) (by decide)
  | exact JV_cL)

set_option hygiene false in
macro "pstepV" : tactic => `(tactic| first
  | with_reducible apply pc_seqJ
  | ((with_reducible refine pc_op (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first
        | nt
        | hk
        | jv
        | ((with_reducible apply ob_i2osp_c); intro v hv; have hv := hv.1;
            simp only [JL, cL] at hv; bg_simp; omega)
        | ob
        | plin)
  | ((with_reducible refine pc_op (C := 4 * (cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first
        | nt
        | hk
        | jv
        | ob
        | pprod)
  | ((with_reducible refine pc_const0 (C := 16 * cw L n tr) ?_ ?_ ?_ ?_) <;>
      first
        | nt
        | jv
        | (simp only [bsize]; bg_simp; decide)
        | (simp only [Val.size]; decide)
        | (simp only [bsize, List.length_cons, List.length_nil, List.length_replicate]; bnd)
        | (simp only [Val.size, List.length_cons, List.length_nil, List.length_replicate]; bnd)
        | (simp only [bsize]; bg_simp; exact le_rfl)
        | (simp only [bsize]; exact (bits_le_self _).trans (by bnd))
        | exact le_trans (Nat.add_le_add_right (show Val.size _ ≤ 8 by decide) 1) (by bnd)
        | exact le_trans (Nat.add_le_add_right (size_num_le _) 1) (by bnd))
  | pmacs jv)

variable {L n e y : Nat}

theorem bits_two_pow_le (t : Nat) : bits (2 ^ t) ≤ t + 1 :=
  (bits_le_iff _ _).2 (Nat.pow_lt_pow_right (by norm_num) (by omega))

abbrev setupC (L n tr : Nat) : Nat :=
  64 * (cw L n tr * cw L n tr * cw L n tr) + (bits n - 1) * (4 * (cw L n tr * cw L n tr) + 1) + 2

abbrev TS : List Nat := [3, 4, 43, 60, 78]

abbrev setupTailC (L n tr : Nat) : Nat :=
  400 * (cw L n tr * cw L n tr) + 400 * cw L n tr + (bits n - 1) * (4 * (cw L n tr * cw L n tr) + 1) + 2

set_option maxHeartbeats 8000000 in
theorem pc_setupTail (hn : 0 < n) (tr : Nat) :
    PC 0 (JV L n) (JV L n) (Bg L n tr 0 0) TS TS (setupTailC L n tr) (block [
      .op cBits .bits [rN],
      .op 100 .add [cBits, c7], .op cK .div [100, c8],
      .op 101 .sub [cBits, c1], .op 102 .add [101, c7], .op cEm .div [102, c8],
      .op 108 .add [101, c0], lit cTop 1, .loop 108 c1 (.op cTop .mul [cTop, c2]),
      .op cMLen .sub [cEm, cL1],
      .op 103 .add [cMLen, cL], .op 104 .sub [103, c1], .op cB .div [104, cL],
      .op cBL .mul [cB, cL],
      .op 105 .mul [c8, cEm], .op cUnused .sub [105, 101],
      .op cPs .sub [cEm, c2L2],
      .op cMLen1 .sub [cMLen, c1],
      .op cBLm .sub [cBL, cMLen]]) := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have hb1 := one_le_bits hn
  let P1 : View → Prop := fun v => v.1 cBits = .num (bits n)
  let P2 : View → Prop := fun v => v.1 101 = .num (bits n - 1)
  let P3 : View → Prop := fun v => v.1 108 = .num (bits n - 1)
  have m26 : PC 0 (JV L n) (fun v => JV L n v ∧ P1 v) (Bg L n tr 0 0) TS TS
      (320 * (cw L n tr * cw L n tr)) (.op cBits .bits [rN]) := by
    refine pc_opG (Or.inl rfl) (by decide) ?_ ?_ (fun _ _ hB hx => hB.upd' hx) (by pmac)
    · exact fun v h hb => (ob_bits (J := JV L n) (by decide) (by bnd)) v h hb
    · intro v h _
      refine ⟨JV_upd (by decide) (by decide) (by decide) (by decide) (by decide) v _ h, ?_⟩
      simp [P1, upd, Op.eval, h.2.1]
  have hP1 : ∀ v w, (∀ r ∈ [cBits], w.1 r = v.1 r) → P1 v → P1 w :=
    fun v w h hp => (h cBits (by simp)).trans hp
  have hP2 : ∀ v w, (∀ r ∈ [101], w.1 r = v.1 r) → P2 v → P2 w :=
    fun v w h hp => (h 101 (by simp)).trans hp
  have m27 : PC 0 (fun v => JV L n v ∧ P1 v) (fun v => JV L n v ∧ P1 v) (Bg L n tr 0 0) TS TS
      (16 * cw L n tr) (.op 100 .add [cBits, c7]) :=
    pc_frame [cBits] P1 hP1 (by decide) (by pstepV)
  have m28 : PC 0 (fun v => JV L n v ∧ P1 v) (fun v => JV L n v ∧ P1 v) (Bg L n tr 0 0) TS TS
      (4 * (cw L n tr * cw L n tr)) (.op cK .div [100, c8]) :=
    pc_frame [cBits] P1 hP1 (by decide) (by pstepV)
  have m29 : PC 0 (fun v => JV L n v ∧ P1 v) (fun v => JV L n v ∧ P2 v) (Bg L n tr 0 0) TS TS
      (16 * cw L n tr) (.op 101 .sub [cBits, c1]) := by
    refine pc_opG (Or.inl rfl) (by decide) ?_ ?_ (fun _ _ hB hx => hB.upd' hx) (by plin)
    · exact fun v h hb => (ob_sub (J := fun v => JV L n v ∧ P1 v) (by decide) (by bnd)) v h hb
    · intro v h _
      refine ⟨JV_upd (by decide) (by decide) (by decide) (by decide) (by decide) v _ h.1, ?_⟩
      have h2 : v.1 cBits = .num (bits n) := h.2
      simp [P2, upd, Op.eval, h2, h.1.2.2.2.1]
  have m30 : PC 0 (fun v => JV L n v ∧ P2 v) (fun v => JV L n v ∧ P2 v) (Bg L n tr 0 0) TS TS
      (16 * cw L n tr) (.op 102 .add [101, c7]) :=
    pc_frame [101] P2 hP2 (by decide) (by pstepV)
  have m31 : PC 0 (fun v => JV L n v ∧ P2 v) (fun v => JV L n v ∧ P2 v) (Bg L n tr 0 0) TS TS
      (4 * (cw L n tr * cw L n tr)) (.op cEm .div [102, c8]) :=
    pc_frame [101] P2 hP2 (by decide) (by pstepV)
  have m32 : PC 0 (fun v => JV L n v ∧ P2 v) (fun v => JV L n v ∧ P3 v) (Bg L n tr 0 0) TS TS
      (16 * cw L n tr) (.op 108 .add [101, c0]) := by
    refine pc_opG (Or.inl rfl) (by decide) ?_ ?_ (fun _ _ hB hx => hB.upd' hx) (by plin)
    · intro v h _
      have h2 : v.1 101 = .num (bits n - 1) := h.2
      simp only [List.map, Op.eval, bsize, h2, h.1.2.2.1, toNat_num, Nat.add_zero]
      bg_simp
      exact (bits_le_self _).trans (by omega)
    · intro v h _
      refine ⟨JV_upd (by decide) (by decide) (by decide) (by decide) (by decide) v _ h.1, ?_⟩
      have h2 : v.1 101 = .num (bits n - 1) := h.2
      simp [P3, upd, Op.eval, h2, h.1.2.2.1]
  have m33 : PC 0 (fun v => JV L n v ∧ P3 v)
      (fun v => JV L n v ∧ P3 v ∧ v.1 cTop = .num 1) (Bg L n tr 0 0) TS TS
      (16 * cw L n tr) (lit cTop 1) :=
    pc_constG (by decide) (fun v h => ⟨JV_upd (by decide) (by decide) (by decide) (by decide)
      (by decide) v _ h.1, by simpa [P3, upd] using h.2, by simp [upd]⟩)
      (by bg_simp; simp only [bsize]; exact (bits_le_self _).trans hb1)
      (le_trans (Nat.add_le_add_right (show Val.size _ ≤ 8 by decide) 1) (by bnd))
  let Jk : Nat → View → Prop := fun k v =>
    JV L n v ∧ ∃ t, v.1 cTop = .num (2 ^ t) ∧ t + k = bits n - 1
  have m34 : PC 0 (fun v => JV L n v ∧ P3 v ∧ v.1 cTop = .num 1) (JV L n) (Bg L n tr 0 0) TS TS
      ((bits n - 1) * (4 * (cw L n tr * cw L n tr) + 1) + 2) (.loop 108 c1 (.op cTop .mul [cTop, c2])) := by
    refine pc_loopI (J' := JV L n) Jk ?_ ?_ (fun _ _ h => h.1)
    · intro v h
      have h3 : v.1 108 = .num (bits n - 1) := h.2.1
      exact ⟨⟨h.1, 0, by simp [h.2.2], by omega⟩, by simp [h3]⟩
    · intro k
      refine pc_opG (Or.inl rfl) (by decide) ?_ ?_ (fun _ _ hB hx => hB.upd' hx) (by pprod)
      · intro v h _
        obtain ⟨t, ht, htk⟩ := h.2
        simp only [List.map, Op.eval, bsize, ht, h.1.2.2.2.2, toNat_num]
        bg_simp
        have := bits_two_pow_le (t + 1)
        rw [show 2 ^ t * 2 = 2 ^ (t + 1) by ring]
        omega
      · intro v h _
        obtain ⟨t, ht, htk⟩ := h.2
        refine ⟨JV_upd (by decide) (by decide) (by decide) (by decide) (by decide) v _ h.1,
          t + 1, ?_, by omega⟩
        simp [upd, Op.eval, ht, h.1.2.2.2.2, pow_succ]
  apply pc_fin
  case h =>
    simp only [block_cons₂, block_one]
    apply pc_seq m26; apply pc_seq m27; apply pc_seq m28; apply pc_seq m29; apply pc_seq m30
    apply pc_seq m31; apply pc_seq m32; apply pc_seq m33; apply pc_seq m34
    repeat pstepV
  case hC => simp only [setupTailC]; omega
  case hT => decide

theorem setupC_ge (hn : 0 < n) :
    16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr +
    (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr +
    (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr +
    (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr +
    (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr + (16 * cw L n tr +
    (16 * cw L n tr + setupTailC L n tr))))))))))))))))))))))))) ≤ setupC L n tr := by
  have hW := cw_pow (L := L) (tr := tr) hn
  simp only [setupC, setupTailC]
  generalize (bits n - 1) * (4 * (cw L n tr * cw L n tr) + 1) = X
  generalize cw L n tr * cw L n tr * cw L n tr = W3 at *
  generalize cw L n tr * cw L n tr = W2 at *
  generalize cw L n tr = W at *
  omega

set_option maxHeartbeats 8000000 in
theorem pc_setup (hn : 0 < n) (tr : Nat) :
    PC 0 (fun v => JL L v ∧ v.1 rN = .num n) (JV L n) (Bg L n tr 0 0) TS TS (setupC L n tr)
      (setup L tr) := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have hb1 := one_le_bits hn
  have s0 : PC 0 (fun v => JL L v ∧ v.1 rN = .num n)
      (fun v => JL L v ∧ v.1 rN = .num n ∧ v.1 c0 = .num 0) (Bg L n tr 0 0) TS TS
      (16 * cw L n tr) (lit c0 0) :=
    pc_constG (by decide) (fun v h => ⟨JL_upd (by decide) v _ h.1, by simpa [upd] using h.2,
      by simp [upd]⟩) (by simp [bsize, bits]) (le_trans (Nat.add_le_add_right (show Val.size _ ≤ 8 by decide) 1) (by bnd))
  have s1 : PC 0 (fun v => JL L v ∧ v.1 rN = .num n ∧ v.1 c0 = .num 0)
      (fun v => JL L v ∧ v.1 rN = .num n ∧ v.1 c0 = .num 0 ∧ v.1 c1 = .num 1) (Bg L n tr 0 0)
      TS TS (16 * cw L n tr) (lit c1 1) :=
    pc_constG (by decide) (fun v h => ⟨JL_upd (by decide) v _ h.1, by simpa [upd] using h.2.1,
      by simpa [upd] using h.2.2, by simp [upd]⟩) (by bg_simp; decide)
      (le_trans (Nat.add_le_add_right (show Val.size _ ≤ 8 by decide) 1) (by bnd))
  have s2 : PC 0 (fun v => JL L v ∧ v.1 rN = .num n ∧ v.1 c0 = .num 0 ∧ v.1 c1 = .num 1)
      (JV L n) (Bg L n tr 0 0) TS TS (16 * cw L n tr) (lit c2 2) :=
    pc_constG (by decide) (fun v h => ⟨JL_upd (by decide) v _ h.1, by simpa [upd] using h.2.1,
      by simpa [upd] using h.2.2.1, by simpa [upd] using h.2.2.2, by simp [upd]⟩)
      (by bg_simp; decide) (le_trans (Nat.add_le_add_right (show Val.size _ ≤ 8 by decide) 1) (by bnd))
  apply pc_fin
  case h =>
    simp only [setup, block_cons₂, block_one, lit, litBytes]
    apply pc_seq s0; apply pc_seq s1; apply pc_seq s2
    iterate 23 (apply pc_seqJ; · pstepV)
    exact pc_setupTail hn tr
  case hC => exact setupC_ge hn
  case hT => decide

theorem bndX_start (he : e < n) (hy : y < n) (tr : Nat) :
    BndX (Bg L n tr 0 0) [3, 4, 43, 60, 78] (startL n e y) := by
  intro r _
  simp only [startL, start]
  split_ifs with h0 h1 h2
  · subst h0; simp [bsize, Bg, Bw, Bw0]
  · subst h1; simpa [bsize, Bg, Bw, Bw0] using bits_mono he.le
  · subst h2; simpa [bsize, Bg, Bw, Bw0] using bits_mono hy.le
  · simp [bsize, bits]

theorem setupC_le (hn : 0 < n) : setupC L n tr ≤ 100 * cw L n tr ^ 3 := by
  have hW := cw_pow (L := L) (tr := tr) hn
  have h8 : bits n - 1 ≤ 8 * cw L n tr := by
    have := cw_nb (L := L) (n := n) (tr := tr); omega
  have := Nat.mul_le_mul_right (4 * (cw L n tr * cw L n tr) + 1) h8
  have e : 8 * cw L n tr * (4 * (cw L n tr * cw L n tr) + 1) =
      32 * (cw L n tr * cw L n tr * cw L n tr) + 8 * cw L n tr := by ring
  have e3 : cw L n tr ^ 3 = cw L n tr * cw L n tr * cw L n tr := by ring
  simp only [setupC]
  rw [e3]
  omega

theorem setup_hSet' (hn : 0 < n) (he : e < n) (hy : y < n) (tr : Nat) {S : Stmt}
    (hS : S = setup L tr) :
    ∀ q ∈ support (execC S (startL n e y)),
      PInv L n e y tr q.1 ∧ q.2 ≤ 100 * cw L n tr ^ 3 ∧ (q.1.1 rTries).toNat = tr := by
  intro q hq
  have hpc : PC 0 (fun v => JL L v ∧ v.1 rN = .num n) (JV L n) (Bg L n tr 0 0) TS TS
      (setupC L n tr) S := hS ▸ pc_setup hn tr
  have H := hpc (startL n e y) ⟨by simp [JL, startL, start], by simp [startL, start]⟩
    (bndX_start he hy tr) q hq
  obtain ⟨v₁, he₁, hC, hT, htab⟩ := setup_spec L n e y tr
  have he₂ : execR S (startL n e y) = pure v₁ := hS ▸ he₁
  have h2 : q.1 ∈ support (execR S (startL n e y)) := by
    rw [← execC_view, support_map]; exact ⟨q, hq, rfl⟩
  rw [he₂, support_pure, Set.mem_singleton_iff] at h2
  have ht : (q.1.1 rTries).toNat = tr := by rw [h2, hT]; rfl
  refine ⟨⟨⟨hn, he, h2 ▸ hC, by simp [h2, htab], by simp [h2, htab]⟩, H.2.2⟩, ?_, ht⟩
  have := H.1
  simp only [triesOf, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at this
  exact this.trans (setupC_le hn)

theorem setup_hSet (hn : 0 < n) (he : e < n) (hy : y < n) (tr : Nat) :
    ∀ q ∈ support (execC (setup L tr) (startL n e y)),
      PInv L n e y tr q.1 ∧ q.2 ≤ 100 * cw L n tr ^ 3 ∧ (q.1.1 rTries).toNat = tr :=
  setup_hSet' hn he hy tr rfl

end RsaPss.Proofs.Mach
