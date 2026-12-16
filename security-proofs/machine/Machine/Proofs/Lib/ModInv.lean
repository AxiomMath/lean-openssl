module

public import Machine.Proofs.Lib.Arith

@[expose] public section

namespace Machine.Lib

local notation "nbits" => Spec.Modarith.bits

theorem invLoop_zero (M R0 R1 T0 T1 : Nat) : invLoop M 0 R0 R1 T0 T1 = T0 := rfl

theorem invLoop_stop (M k R0 T0 T1 : Nat) : invLoop M k R0 0 T0 T1 = T0 := by
  cases k <;> simp [invLoop]

theorem invLoop_succ {M k R0 R1 T0 T1 : Nat} (h : R1 ≠ 0) :
    invLoop M (k + 1) R0 R1 T0 T1 =
      invLoop M k R1 (R0 % R1) T1 ((T0 + M - R0 / R1 * T1 % M) % M) := by
  simp [invLoop, h]

theorem invLoop_spec {M A : Nat} (hM : 0 < M) :
    ∀ k R0 R1 T0 T1 : Nat, R1 ≤ k → T0 < M → T1 < M →
      ((T0 : ZMod M) * A = R0) → ((T1 : ZMod M) * A = R1) →
      invLoop M k R0 R1 T0 T1 < M ∧
        ((invLoop M k R0 R1 T0 T1 : ZMod M) * A = (Nat.gcd R0 R1 : Nat))
  | 0, R0, R1, T0, T1, hk, h0, _, e0, _ => by
    have : R1 = 0 := by omega
    subst this
    rw [invLoop_zero, Nat.gcd_zero_right]
    exact ⟨h0, e0⟩
  | k + 1, R0, R1, T0, T1, hk, h0, h1, e0, e1 => by
    by_cases hR1 : R1 = 0
    · subst hR1
      rw [invLoop_stop, Nat.gcd_zero_right]
      exact ⟨h0, e0⟩
    · rw [invLoop_succ hR1]
      have hlt := Nat.mod_lt R0 (Nat.pos_of_ne_zero hR1)
      have hv := Nat.mod_lt (R0 / R1 * T1) hM
      have hg : Nat.gcd R1 (R0 % R1) = Nat.gcd R0 R1 := by
        rw [Nat.gcd_comm R0 R1, Nat.gcd_rec R1 R0, Nat.gcd_comm]
      rw [← hg]
      refine invLoop_spec hM k R1 (R0 % R1) T1 _ (by omega) h1 (Nat.mod_lt _ hM) e1 ?_
      have hsub : ((T0 + M - R0 / R1 * T1 % M : Nat) : ZMod M) =
          (T0 : ZMod M) + M - ((R0 / R1 * T1 % M : Nat) : ZMod M) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      have hR0 : ((R0 % R1 : Nat) : ZMod M) = (R0 : ZMod M) - R1 * (R0 / R1 : Nat) := by
        have := Nat.mod_add_div R0 R1
        have : ((R0 % R1 + R1 * (R0 / R1) : Nat) : ZMod M) = R0 := by rw [this]
        push_cast at this
        rw [← this]; ring
      rw [ZMod.natCast_mod, hsub, ZMod.natCast_mod, ZMod.natCast_self, hR0, ← e0, ← e1]
      push_cast
      ring

theorem euclidInv_spec {A M : Nat} (hM : 0 < M) :
    euclidInv A M < M ∧ ((euclidInv A M : ZMod M) * A = (Nat.gcd A M : Nat)) := by
  have h := invLoop_spec (A := A) hM M M (A % M) 0 (1 % M) (Nat.mod_lt _ hM).le hM
    (Nat.mod_lt _ hM) (by simp) (by rw [ZMod.natCast_mod, ZMod.natCast_mod]; simp)
  rw [Nat.gcd_comm M (A % M), ← Nat.gcd_rec, Nat.gcd_comm M A] at h
  exact h

theorem euclidInv_lt {A M : Nat} (hM : 0 < M) : euclidInv A M < M := (euclidInv_spec hM).1

theorem euclidInv_mul {A M : Nat} (hM : 0 < M) (h : Nat.Coprime A M) :
    A * euclidInv A M % M = 1 % M := by
  have := (euclidInv_spec (A := A) hM).2
  rw [h.gcd_eq_one, Nat.cast_one, mul_comm] at this
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, this, Nat.cast_one]

theorem euclidInv_eq_gcdA {A M : Nat} (hM : 0 < M) (h : Nat.Coprime A M) :
    euclidInv A M = ((Nat.gcdA A M) % (M : Int)).toNat := by
  set g := ((Nat.gcdA A M) % (M : Int)).toNat
  have hnn : 0 ≤ Nat.gcdA A M % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM.ne')
  have hk : (g : ℤ) = Nat.gcdA A M % (M : ℤ) := Int.toNat_of_nonneg hnn
  have hgM : g < M := by
    have := Int.emod_lt_of_pos (Nat.gcdA A M) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega
  have hAg : (A : ZMod M) * g = 1 := by
    have hg := Nat.gcd_eq_gcd_ab A M
    rw [h.gcd_eq_one] at hg
    have hcast : ((g : ℕ) : ZMod M) = ((Nat.gcdA A M : ℤ) : ZMod M) := by
      calc ((g : ℕ) : ZMod M) = (((g : ℕ) : ℤ) : ZMod M) := (Int.cast_natCast _).symm
        _ = _ := by rw [hk, ZMod.intCast_mod]
    have h1 := congrArg (fun z : ℤ => (z : ZMod M)) hg
    simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero] at h1
    rw [hcast, ← h1]
  obtain ⟨hx, hxA⟩ := euclidInv_spec (A := A) hM
  rw [h.gcd_eq_one, Nat.cast_one] at hxA
  have : (euclidInv A M : ZMod M) = g := by
    calc (euclidInv A M : ZMod M) = euclidInv A M * (A * g) := by rw [hAg, mul_one]
      _ = (euclidInv A M * A) * g := by ring
      _ = g := by rw [hxA, one_mul]
  have := congrArg ZMod.val this
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hgM] at this

def modInvPer (sm : Nat) : Nat := 20 * (sm + 1) ^ 2

def ModInvInv (s : State) (tmp m A M sm c0 k : Nat) (s' : State) : Prop :=
  ∃ R0 R1 T0 T1 : Nat,
    s'.regs tmp = .num R0 ∧ s'.regs (tmp + 1) = .num R1 ∧ s'.regs (tmp + 2) = .num T0 ∧
    s'.regs (tmp + 3) = .num T1 ∧ s'.regs (tmp + 7) = .num 0 ∧
    (∀ q < tmp, s'.regs q = s.regs q) ∧ s'.tables = s.tables ∧ s'.io = s.io ∧
    R1 < R0 ∧ R0 ≤ M ∧ T0 < M ∧ T1 < M ∧ invLoop M k R0 R1 T0 T1 = euclidInv A M ∧
    s'.cost + (nbits R0 + nbits R1) * modInvPer sm ≤ c0

theorem modInvPer_ge {s0 s1 sq sQT sT0 sT1 sV sTM sW sU sX sm : Nat} (h0 : s0 ≤ sm) (h1 : s1 ≤ sm)
    (hq : sq ≤ sm) (hQT : sQT ≤ sq + sT1) (hT0 : sT0 ≤ sm) (hT1 : sT1 ≤ sm) (hV : sV ≤ sm)
    (hTM : sTM ≤ sm + 1) (hW : sW ≤ sm + 1) (hU : sU ≤ sm) (hX : sX ≤ sm) :
    1 + (s0 + 1) * (s1 + 1) + (s0 + 1) * (s1 + 1) + (s1 + 0 + s1 + 1) + (sU + 0 + sU + 1) +
      (sq + 1) * (sT1 + 1) + (sQT + 1) * (sm + 1) + (sT0 + sm + sTM + 1) +
      (sTM + sV + sW + 1) + (sW + 1) * (sm + 1) + (sT1 + 0 + sT1 + 1) + (sX + 0 + sX + 1)
      ≤ modInvPer sm := by
  unfold modInvPer
  have p1 : (s0 + 1) * (s1 + 1) ≤ (sm + 1) * (sm + 1) := Nat.mul_le_mul (by omega) (by omega)
  have p2 : (sq + 1) * (sT1 + 1) ≤ (sm + 1) * (sm + 1) := Nat.mul_le_mul (by omega) (by omega)
  have p3 : (sQT + 1) * (sm + 1) ≤ (2 * sm + 1) * (sm + 1) := Nat.mul_le_mul_right _ (by omega)
  have p4 : (sW + 1) * (sm + 1) ≤ (sm + 2) * (sm + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem modInv_step {s s' : State} {m tmp A M sm c0 k : Nat} (hm : m < tmp)
    (hM : (s.regs m).toNat = M) (hsm : (s.regs m).size = sm) (hM0 : 0 < M)
    (hsM : ∀ n ≤ M, (Val.num n).size ≤ sm)
    (h : ModInvInv s tmp m A M sm c0 (k + 1) s') (hc : s'.regs (tmp + 1) ≠ .num 0) :
    WP (modInvBody m tmp) (s'.paid 1) (ModInvInv s tmp m A M sm c0 k) := by
  obtain ⟨R0, R1, T0, T1, h0, h1, ht0, ht1, hz, hregs, htab, hio, h10, hR0, hT0, hT1, hinv,
    hcost⟩ := h
  have hR10 : R1 ≠ 0 := by rintro rfl; exact hc h1
  have hm' : s'.regs m = s.regs m := hregs m hm
  have hlt := Nat.mod_lt R0 (Nat.pos_of_ne_zero hR10)
  have hv := Nat.mod_lt (R0 / R1 * T1) hM0
  have hpot := bits_lt_of_two_mul_lt (two_mul_mod_lt (a := R0) (Nat.pos_of_ne_zero hR10) h10.le)
  have s0 := hsM R0 hR0
  have s1 := hsM R1 (by omega)
  have sq := hsM (R0 / R1) (le_trans (Nat.div_le_self _ _) hR0)
  have sU := hsM (R0 % R1) (by omega)
  have sT0 := hsM T0 hT0.le
  have sT1 := hsM T1 hT1.le
  have sV := hsM _ hv.le
  have sQT := size_mul_le (R0 / R1) T1
  have sTM : (Val.num (T0 + M)).size ≤ sm + 1 := by
    have := size_add_le T0 M; have := hsM M le_rfl; omega
  have sW : (Val.num (T0 + M - R0 / R1 * T1 % M)).size ≤ sm + 1 :=
    le_trans (size_num_mono (Nat.sub_le _ _)) sTM
  have sW' := hsM ((T0 + M - R0 / R1 * T1 % M) % M) (Nat.mod_lt _ hM0).le
  unfold modInvBody
  simp only []
  mstep; msimp; simp only [h0, h1, toNat_num]
  mstep; msimp; simp only [h0, h1, toNat_num]
  mstep; msimp; simp only [h1, hz, toNat_num, Nat.add_zero]
  mstep; msimp; simp only [hz, toNat_num, Nat.add_zero]
  mstep; msimp; simp only [ht1, toNat_num]
  mstep; msimp; simp only [hm', hM, toNat_num]
  mstep; msimp; simp only [ht0, hm', hM, toNat_num]
  mstep; msimp; simp only [toNat_num]
  mstep; msimp; simp only [hm', hM, toNat_num]
  mstep; msimp; simp only [ht1, hz, toNat_num, Nat.add_zero]
  mstep; msimp; simp only [hz, toNat_num, Nat.add_zero]
  refine ⟨R1, R0 % R1, T1, (T0 + M - R0 / R1 * T1 % M) % M, by msimp, by msimp, by msimp,
    by msimp, by msimp; exact hz, fun q hq => by msimp; exact hregs q hq, by msimp; exact htab,
    by msimp; exact hio, hlt, by omega, hT1, Nat.mod_lt _ hM0,
    by rw [← invLoop_succ hR10]; exact hinv,
    ?_⟩
  msimp
  simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, hsm]
  have := modInvPer_ge s0 s1 sq sQT sT0 sT1 sV sTM sW sU sW'
  have hp : (nbits R1 + nbits
      (R0 % R1) + 1) * modInvPer sm ≤ (nbits R0 + nbits R1) * modInvPer sm :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hp
  linarith

theorem modInv_spec {dst a m tmp : Nat} (s : State) (hdst : dst < tmp) (ha : a < tmp)
    (hm : m < tmp) (hm0 : 0 < (s.regs m).toNat) :
    Computes (modInv dst a m tmp) tmp [(dst, .num (euclidInv (s.regs a).toNat (s.regs m).toNat))]
      (modInvCost (s.regs a).size (s.regs m).size) s := by
  generalize hA : (s.regs a).toNat = A
  generalize hM : (s.regs m).toNat = M at hm0
  generalize hsa : (s.regs a).size = sa
  generalize hsm : (s.regs m).size = sm
  have hsM : ∀ n ≤ M, (Val.num n).size ≤ sm := fun n h => by
    rw [← hsm]; exact le_trans (size_num_mono (hM ▸ h)) (size_toNat_le _)
  have hAM := Nat.mod_lt A hm0
  have hpot0 : nbits M + nbits (A % M) ≤ 16 * sm := by
    have := bits_le_size M; have := bits_le_size (A % M)
    have := hsM M le_rfl; have := hsM (A % M) hAM.le
    omega
  have hper : (nbits M + nbits (A % M)) * modInvPer sm ≤ 16 * sm * modInvPer sm :=
    Nat.mul_le_mul_right _ hpot0
  let c0 := s.cost + ((sa + 1) * (sm + 1) + 4 * sm + 8) + (nbits M + nbits (A % M)) * modInvPer sm
  have fin : ∀ s' k, ModInvInv s tmp m A M sm c0 k s' →
      (s'.regs (tmp + 1) = .num 0 ∨ k = 0) → ∀ c, c ≤ 1 →
      WP (seqs [.op dst .add [tmp + 2, tmp + 7]]) (s'.paid c)
        (Post tmp [(dst, .num (euclidInv A M))] (modInvCost sa sm) s) := by
    rintro s' k ⟨R0, R1, T0, T1, h0, h1, ht0, ht1, hz, hregs, htab, hio, h10, hR0, hT0, hT1,
      hinv, hcost⟩ hend c hc
    have hT : T0 = euclidInv A M := by
      rcases hend with h | h
      · rw [h1] at h; injection h with h; subst h; rw [← hinv, invLoop_stop]
      · subst h; rw [← hinv, invLoop_zero]
    have sT0 := hsM T0 hT0.le
    mstep
    msimp
    simp only [ht0, hz, toNat_num, Nat.add_zero]
    refine ⟨fun q hq hq' => ?_, by simp [htab], by simp [hio], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq'
      simp [Function.update_of_ne hq', hregs q hq]
    · simp [hT]
    · simp only [State.set_cost, State.paid_cost, linear, List.sum_cons, List.sum_nil,
        size_num_zero]
      simp only [c0] at hcost
      have : 0 ≤ (nbits R0 + nbits R1) * modInvPer sm := Nat.zero_le _
      unfold modInvCost modInvPer at *
      nlinarith
  unfold Computes modInv
  simp only []
  mstep; mstep; mstep; mstep; mstep; mstep
  refine wp_seqs_cons (List.cons_ne_nil _ _) ?_
  refine wp_loop (ModInvInv s tmp m A M sm c0) ?_ (fun s' h => by
      have := fin s' 0 h (.inr rfl) 0 (by omega); rwa [State.paid_zero] at this)
    (fun k s' h hc => fin s' (k + 1) h (.inl hc) 1 le_rfl)
    (fun k s' h hc => modInv_step hm hM hsm hm0 hsM h hc)
  simp only [ModInvInv]
  msimp
  simp only [toNat_num, hA, hM, hsa, hsm, Nat.add_zero]
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, by msimp, fun q hq => by msimp, trivial, trivial,
    hAM, le_rfl, hm0, Nat.mod_lt _ hm0, rfl, ?_⟩
  simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, size_num_one, c0]
  have := hsM M le_rfl
  omega

end Machine.Lib
