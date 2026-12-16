module

public import Machine.Proofs.Lib.Arith

@[expose] public section

namespace Machine.Lib

local notation "nbits" => Spec.Modarith.bits

def powPer (sb sm : Nat) : Nat := 4 * (sb + 1) + 6 * (sm + 1) ^ 2 + 2

def PowInv (s : State) (tmp A B M per c0 k : Nat) (s' : State) : Prop :=
  ∃ X R E : Nat,
    s'.regs tmp = .num X ∧ s'.regs (tmp + 1) = .num R ∧ s'.regs (tmp + 2) = .num E ∧
    s'.regs (tmp + 4) = .num 2 ∧ s'.regs (tmp + 6) = .num 0 ∧
    (∀ q < tmp, s'.regs q = s.regs q) ∧ s'.tables = s.tables ∧ s'.io = s.io ∧
    X < M ∧ R < M ∧ E ≤ B ∧ nbits E ≤ k ∧ R * X ^ E % M = A ^ B % M ∧
    s'.cost + nbits E * per ≤ c0

theorem powPer_odd {sE sR sX sRX sXX sb sm : Nat} (hE : sE ≤ sb) (hR : sR ≤ sm) (hX : sX ≤ sm)
    (hRX : sRX ≤ sR + sX) (hXX : sXX ≤ sX + sX) :
    1 + (sE + 1) * (1 + 1) + 1 + (sR + 1) * (sX + 1) + (sRX + 1) * (sm + 1) +
      (sX + 1) * (sX + 1) + (sXX + 1) * (sm + 1) + (sE + 1) * (1 + 1) ≤ powPer sb sm := by
  unfold powPer
  have p1 : (sR + 1) * (sX + 1) ≤ (sm + 1) * (sm + 1) := Nat.mul_le_mul (by omega) (by omega)
  have p2 : (sRX + 1) * (sm + 1) ≤ (2 * sm + 1) * (sm + 1) := Nat.mul_le_mul_right _ (by omega)
  have p3 : (sX + 1) * (sX + 1) ≤ (sm + 1) * (sm + 1) := Nat.mul_le_mul (by omega) (by omega)
  have p4 : (sXX + 1) * (sm + 1) ≤ (2 * sm + 1) * (sm + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem powPer_even {sE sX sXX sb sm : Nat} (hE : sE ≤ sb) (hX : sX ≤ sm)
    (hXX : sXX ≤ sX + sX) :
    1 + (sE + 1) * (1 + 1) + 1 + 1 + (sX + 1) * (sX + 1) + (sXX + 1) * (sm + 1) +
      (sE + 1) * (1 + 1) ≤ powPer sb sm := by
  unfold powPer
  have p3 : (sX + 1) * (sX + 1) ≤ (sm + 1) * (sm + 1) := Nat.mul_le_mul (by omega) (by omega)
  have p4 : (sXX + 1) * (sm + 1) ≤ (2 * sm + 1) * (sm + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem powMod_step {s s' : State} {m tmp A B M sb sm c0 k : Nat} (hm : m < tmp)
    (hM : (s.regs m).toNat = M) (hsm : (s.regs m).size = sm) (hM0 : 0 < M)
    (hsM : ∀ n < M, (Val.num n).size ≤ sm) (hsB : ∀ n ≤ B, (Val.num n).size ≤ sb)
    (h : PowInv s tmp A B M (powPer sb sm) c0 (k + 1) s') (hc : s'.regs (tmp + 2) ≠ .num 0) :
    WP (powModBody m tmp) (s'.paid 1) (PowInv s tmp A B M (powPer sb sm) c0 k) := by
  obtain ⟨X, R, E, hX, hR, hE, h2, hz, hregs, htab, hio, hXM, hRM, hEB, hEk, hinv, hcost⟩ := h
  have hE0 : E ≠ 0 := by rintro rfl; exact hc hE
  have hsX := hsM X hXM
  have hsR := hsM R hRM
  have hsE := hsB E hEB
  have hm' : s'.regs m = s.regs m := hregs m hm
  have hbE := bits_div_two hE0
  have q1 := size_mul_le R X
  have q2 := size_mul_le X X
  unfold powModBody
  simp only []
  mstep
  msimp
  simp only [hE, h2, toNat_num]
  refine wp_seqs_cons (List.cons_ne_nil _ _) (wp_ite ?_ ?_) <;> intro hbit <;>
    simp (disch := omega) only [State.paid_regs, State.set_regs, Function.update_self,
      Function.update_of_ne, ne_eq, Val.num.injEq] at hbit
  ·
    mstep; msimp; simp only [hR, hX, toNat_num]
    mstep; msimp; simp only [hm', hM, toNat_num]
    mstep; msimp; simp only [hX, toNat_num]
    mstep; msimp; simp only [hm', hM, toNat_num]
    mstep; msimp; simp only [hE, h2, toNat_num]
    have hE2 : E = 2 * (E / 2) + 1 := by omega
    refine ⟨X * X % M, R * X % M, E / 2, by msimp, by msimp, by msimp, by msimp; exact h2,
      by msimp; exact hz, fun q hq => by msimp; exact hregs q hq, by msimp; exact htab,
      by msimp; exact hio, Nat.mod_lt _ hM0, Nat.mod_lt _ hM0,
      le_trans (Nat.div_le_self _ _) hEB, by omega, ?_, ?_⟩
    · have h := (Nat.mod_modEq (R * X) M).mul ((Nat.mod_modEq (X * X) M).pow (E / 2))
      have e : R * X * (X * X) ^ (E / 2) = R * X ^ E := by
        conv_rhs => rw [hE2]
        ring
      rw [e] at h
      exact h.trans hinv
    · msimp
      simp only [size_num_two, hsm]
      have := powPer_odd (sb := sb) hsE hsR hsX q1 q2
      rw [← hbE, Nat.add_mul, Nat.one_mul] at hcost
      linarith
  ·
    mstep
    mstep; msimp; simp only [hX, toNat_num]
    mstep; msimp; simp only [hm', hM, toNat_num]
    mstep; msimp; simp only [hE, h2, toNat_num]
    have hE2 : E = 2 * (E / 2) := by omega
    refine ⟨X * X % M, R, E / 2, by msimp, by msimp; exact hR, by msimp, by msimp; exact h2,
      by msimp; exact hz, fun q hq => by msimp; exact hregs q hq, by msimp; exact htab,
      by msimp; exact hio, Nat.mod_lt _ hM0, hRM,
      le_trans (Nat.div_le_self _ _) hEB, by omega, ?_, ?_⟩
    · have h := (Nat.ModEq.refl R).mul ((Nat.mod_modEq (X * X) M).pow (E / 2))
      have e : R * (X * X) ^ (E / 2) = R * X ^ E := by
        conv_rhs => rw [hE2]
        ring
      rw [e] at h
      exact h.trans hinv
    · msimp
      simp only [size_num_two, hsm]
      have := powPer_even (sb := sb) hsE hsX q2
      rw [← hbE, Nat.add_mul, Nat.one_mul] at hcost
      linarith

theorem powModCost_mono {sa sb sm sa' sb' sm' : Nat} (ha : sa ≤ sa') (hb : sb ≤ sb')
    (hm : sm ≤ sm') : powModCost sa sb sm ≤ powModCost sa' sb' sm' := by
  unfold powModCost
  have h1 : (sa + 1) * (sm + 1) ≤ (sa' + 1) * (sm' + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (sm + 1) ^ 2 ≤ (sm' + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : 80 * (sb + 1) * (sb + 1 + (sm + 1) ^ 2) ≤ 80 * (sb' + 1) * (sb' + 1 + (sm' + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem powModCost_ge (sa sb sm : Nat) :
    (sa + 1) * (sm + 1) + 2 * (sm + 1) + 2 * sb + 7 + 8 * sb * powPer sb sm + 1 + (2 * sm + 1) ≤
      powModCost sa sb sm := by
  unfold powModCost powPer
  nlinarith

theorem powMod_spec_le {dst a b m tmp : Nat} (s : State) (hdst : dst < tmp) (ha : a < tmp)
    (hb : b < tmp) (hm : m < tmp) (hm0 : 0 < (s.regs m).toNat) {C : Nat}
    (hC : ((s.regs a).size + 1) * ((s.regs m).size + 1) + 2 * ((s.regs m).size + 1) +
      2 * (s.regs b).size + 7 + nbits (s.regs b).toNat * powPer (s.regs b).size (s.regs m).size +
      1 + (2 * (s.regs m).size + 1) ≤ C) :
    Computes (powMod dst a b m tmp) tmp
      [(dst, .num ((s.regs a).toNat ^ (s.regs b).toNat % (s.regs m).toNat))]
      C s := by
  generalize hA : (s.regs a).toNat = A
  generalize hB : (s.regs b).toNat = B at hC ⊢
  generalize hM : (s.regs m).toNat = M at hm0
  generalize hsa : (s.regs a).size = sa at hC
  generalize hsb : (s.regs b).size = sb at hC
  generalize hsm : (s.regs m).size = sm at hC
  have hsM : ∀ n < M, (Val.num n).size ≤ sm := fun n h => by
    rw [← hsm]; exact le_trans (size_lt_le (hM ▸ h)) (size_toNat_le _)
  have hsB : ∀ n ≤ B, (Val.num n).size ≤ sb := fun n h => by
    rw [← hsb]; exact le_trans (size_num_mono (hB ▸ h)) (size_toNat_le _)
  let c0 := s.cost + ((sa + 1) * (sm + 1) + 2 * (sm + 1) + 2 * sb + 7) + nbits B * powPer sb sm
  have fin : ∀ s' k, PowInv s tmp A B M (powPer sb sm) c0 k s' →
      (s'.regs (tmp + 2) = .num 0 ∨ k = 0) → ∀ c, c ≤ 1 →
      WP (seqs [.op dst .add [tmp + 1, tmp + 6]]) (s'.paid c)
        (Post tmp [(dst, .num (A ^ B % M))] C s) := by
    rintro s' k ⟨X, R, E, hX, hR, hE, h2, hz, hregs, htab, hio, hXM, hRM, hEB, hEk, hinv,
      hcost⟩ hend c hc
    have hE0 : E = 0 := by
      rcases hend with h | h
      · rw [hE] at h; injection h
      · subst h; exact bits_eq_zero.1 (by omega)
    subst hE0
    have hR' : R = A ^ B % M := by
      rw [← hinv, pow_zero, mul_one, Nat.mod_eq_of_lt hRM]
    have h1 : (Val.num R).size ≤ sm := hsM R hRM
    mstep
    msimp
    simp only [hR, hz, toNat_num, Nat.add_zero]
    refine ⟨fun q hq hq' => ?_, by simp [htab], by simp [hio], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq'
      simp [Function.update_of_ne hq', hregs q hq]
    · simp [hR']
    · simp only [State.set_cost, State.paid_cost, linear, List.sum_cons, List.sum_nil,
        size_num_zero]
      simp only [bits_eq_zero.2 rfl, Nat.zero_mul, Nat.add_zero] at hcost
      simp only [c0] at hcost
      omega
  unfold Computes powMod
  simp only []
  mstep; mstep; mstep; mstep; mstep; mstep
  refine wp_seqs_cons (List.cons_ne_nil _ _) ?_
  refine wp_loop (PowInv s tmp A B M (powPer sb sm) c0) ?_ (fun s' h => by
      have := fin s' 0 h (.inr rfl) 0 (by omega); rwa [State.paid_zero] at this)
    (fun k s' h hc => fin s' (k + 1) h (.inl hc) 1 le_rfl)
    (fun k s' h hc => powMod_step hm hM hsm hm0 hsM hsB h hc)
  simp only [PowInv]
  msimp
  simp only [toNat_num, hA, hB, hM, hsa, hsb, hsm, Nat.add_zero]
  refine ⟨_, _, _, rfl, rfl, rfl, by msimp, by msimp, fun q hq => by msimp, trivial, trivial,
    Nat.mod_lt _ hm0, Nat.mod_lt _ hm0, le_rfl, bits_le_self B, ?_, ?_⟩
  · rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, Nat.one_mul]
    exact (Nat.pow_mod _ _ _).symm
  · simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, size_num_one, size_num_two,
      c0]
    have := hsB B le_rfl
    omega

theorem powMod_spec {dst a b m tmp : Nat} (s : State) (hdst : dst < tmp) (ha : a < tmp)
    (hb : b < tmp) (hm : m < tmp) (hm0 : 0 < (s.regs m).toNat) :
    Computes (powMod dst a b m tmp) tmp
      [(dst, .num ((s.regs a).toNat ^ (s.regs b).toNat % (s.regs m).toNat))]
      (powModCost (s.regs a).size (s.regs b).size (s.regs m).size) s := by
  refine powMod_spec_le s hdst ha hb hm hm0 (le_trans ?_ (powModCost_ge _ _ _))
  have hsB : (Val.num (s.regs b).toNat).size ≤ (s.regs b).size := size_toNat_le _
  have hbB : nbits (s.regs b).toNat ≤ 8 * (s.regs b).size :=
    le_trans (bits_le_size _) (by omega)
  have := Nat.mul_le_mul_right (powPer (s.regs b).size (s.regs m).size) hbB
  omega

theorem powPer_eq (sb sm : Nat) : powPer sb sm = 6 * (sm + 1) ^ 2 + 4 * sb + 6 := by
  unfold powPer; ring

theorem powMod_spec_bits {dst a b m tmp : Nat} (s : State) (hdst : dst < tmp) (ha : a < tmp)
    (hb : b < tmp) (hm : m < tmp) (hm0 : 0 < (s.regs m).toNat) :
    Computes (powMod dst a b m tmp) tmp
      [(dst, .num ((s.regs a).toNat ^ (s.regs b).toNat % (s.regs m).toNat))]
      (powModBitsCost (s.regs a).size (s.regs b).size (nbits (s.regs b).toNat) (s.regs m).size)
      s := by
  refine powMod_spec_le s hdst ha hb hm hm0 ?_
  rw [powPer_eq]
  unfold powModBitsCost
  omega

end Machine.Lib
