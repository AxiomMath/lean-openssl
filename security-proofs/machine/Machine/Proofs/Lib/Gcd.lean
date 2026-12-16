module

public import Machine.Proofs.Lib.Arith

@[expose] public section

namespace Machine.Lib

local notation "nbits" => Spec.Modarith.bits

def gcdPot (R0 R1 : Nat) : Nat := nbits R0 + nbits R1 + (if R0 < R1 then 1 else 0)

theorem gcdPot_step {R0 R1 : Nat} (h : R1 ≠ 0) : gcdPot R1 (R0 % R1) + 1 ≤ gcdPot R0 R1 := by
  unfold gcdPot
  have hlt := Nat.mod_lt R0 (Nat.pos_of_ne_zero h)
  rw [if_neg (by omega)]
  by_cases h01 : R0 < R1
  · rw [Nat.mod_eq_of_lt h01, if_pos h01]; omega
  · rw [if_neg h01]
    have := bits_lt_of_two_mul_lt (two_mul_mod_lt (a := R0) (Nat.pos_of_ne_zero h) (by omega))
    omega

def gcdPer (S : Nat) : Nat := (S + 1) ^ 2 + 4 * S + 3

def GcdInv (s : State) (tmp A B S c0 k : Nat) (s' : State) : Prop :=
  ∃ R0 R1 : Nat,
    s'.regs tmp = .num R0 ∧ s'.regs (tmp + 1) = .num R1 ∧ s'.regs (tmp + 3) = .num 0 ∧
    (∀ q < tmp, s'.regs q = s.regs q) ∧ s'.tables = s.tables ∧ s'.io = s.io ∧
    Nat.gcd R0 R1 = Nat.gcd A B ∧ R0 ≤ max A B ∧ R1 ≤ max A B ∧ R1 ≤ k ∧
    s'.cost + gcdPot R0 R1 * gcdPer S ≤ c0

theorem gcd_step {s s' : State} {tmp A B S c0 k : Nat}
    (hsX : ∀ n ≤ max A B, (Val.num n).size ≤ S)
    (h : GcdInv s tmp A B S c0 (k + 1) s') (hc : s'.regs (tmp + 1) ≠ .num 0) :
    WP (gcdBody tmp) (s'.paid 1) (GcdInv s tmp A B S c0 k) := by
  obtain ⟨R0, R1, h0, h1, hz, hregs, htab, hio, hg, hR0, hR1, hk, hcost⟩ := h
  have hR10 : R1 ≠ 0 := by rintro rfl; exact hc h1
  have hlt := Nat.mod_lt R0 (Nat.pos_of_ne_zero hR10)
  have hpot := gcdPot_step (R0 := R0) hR10
  have s0 := hsX R0 hR0
  have s1 := hsX R1 hR1
  have su := hsX (R0 % R1) (by omega)
  unfold gcdBody
  mstep; msimp; simp only [h0, h1, toNat_num]
  mstep; msimp; simp only [h1, hz, toNat_num, Nat.add_zero]
  mstep; msimp; simp only [hz, toNat_num, Nat.add_zero]
  refine ⟨R1, R0 % R1, by msimp, by msimp, by msimp; exact hz,
    fun q hq => by msimp; exact hregs q hq, by msimp; exact htab, by msimp; exact hio,
    by rw [← hg, Nat.gcd_comm R0 R1, Nat.gcd_rec R1 R0, Nat.gcd_comm], hR1, by omega, by omega,
    ?_⟩
  msimp
  simp only [linear, List.sum_cons, List.sum_nil, size_num_zero]
  have p1 : ((Val.num R0).size + 1) * ((Val.num R1).size + 1) ≤ (S + 1) * (S + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have : (gcdPot R1 (R0 % R1) + 1) * gcdPer S ≤ gcdPot R0 R1 * gcdPer S :=
    Nat.mul_le_mul_right _ hpot
  rw [Nat.add_mul, Nat.one_mul] at this
  unfold gcdPer at *
  nlinarith

theorem gcd_spec {dst a b tmp : Nat} (s : State) (hdst : dst < tmp) (ha : a < tmp)
    (hb : b < tmp) :
    Computes (gcd dst a b tmp) tmp [(dst, .num (Nat.gcd (s.regs a).toNat (s.regs b).toNat))]
      (gcdCost (s.regs a).size (s.regs b).size) s := by
  generalize hA : (s.regs a).toNat = A
  generalize hB : (s.regs b).toNat = B
  generalize hsa : (s.regs a).size = sa
  generalize hsb : (s.regs b).size = sb
  have hsA : (Val.num A).size ≤ sa := by rw [← hsa, ← hA]; exact size_toNat_le _
  have hsB : (Val.num B).size ≤ sb := by rw [← hsb, ← hB]; exact size_toNat_le _
  have hsX : ∀ n ≤ max A B, (Val.num n).size ≤ sa + sb := fun n h => by
    have := size_le_max h; omega
  have hpot0 : gcdPot A B ≤ 8 * (sa + sb) + 1 := by
    unfold gcdPot
    have := bits_le_size A
    have := bits_le_size B
    split <;> omega
  have hper : gcdPot A B * gcdPer (sa + sb) ≤ (8 * (sa + sb) + 1) * gcdPer (sa + sb) :=
    Nat.mul_le_mul_right _ hpot0
  let c0 := s.cost + (2 * sa + 2 * sb + 4) + gcdPot A B * gcdPer (sa + sb)
  have fin : ∀ s' k, GcdInv s tmp A B (sa + sb) c0 k s' →
      (s'.regs (tmp + 1) = .num 0 ∨ k = 0) → ∀ c, c ≤ 1 →
      WP (seqs [.op dst .add [tmp, tmp + 3]]) (s'.paid c)
        (Post tmp [(dst, .num (Nat.gcd A B))] (gcdCost sa sb) s) := by
    rintro s' k ⟨R0, R1, h0, h1, hz, hregs, htab, hio, hg, hR0, hR1, hk, hcost⟩ hend c hc
    have hR10 : R1 = 0 := by
      rcases hend with h | h
      · rw [h1] at h; injection h
      · omega
    subst hR10
    rw [Nat.gcd_zero_right] at hg
    have s0 := hsX R0 hR0
    mstep
    msimp
    simp only [h0, hz, toNat_num, Nat.add_zero]
    refine ⟨fun q hq hq' => ?_, by simp [htab], by simp [hio], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq'
      simp [Function.update_of_ne hq', hregs q hq]
    · simp [hg]
    · simp only [State.set_cost, State.paid_cost, linear, List.sum_cons, List.sum_nil,
        size_num_zero]
      simp only [c0] at hcost
      have : 0 ≤ gcdPot R0 0 * gcdPer (sa + sb) := Nat.zero_le _
      unfold gcdCost gcdPer at *
      nlinarith
  unfold Computes gcd
  simp only []
  mstep; mstep; mstep
  refine wp_seqs_cons (List.cons_ne_nil _ _) ?_
  refine wp_loop (GcdInv s tmp A B (sa + sb) c0) ?_ (fun s' h => by
      have := fin s' 0 h (.inr rfl) 0 (by omega); rwa [State.paid_zero] at this)
    (fun k s' h hc => fin s' (k + 1) h (.inl hc) 1 le_rfl)
    (fun k s' h hc => gcd_step hsX h hc)
  simp only [GcdInv]
  msimp
  simp only [toNat_num, hA, hB, hsa, hsb, Nat.add_zero]
  refine ⟨_, _, rfl, rfl, by msimp, fun q hq => by msimp, trivial, trivial,
    rfl, le_max_left _ _, le_max_right _ _, le_rfl, ?_⟩
  simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, c0]
  omega

end Machine.Lib
