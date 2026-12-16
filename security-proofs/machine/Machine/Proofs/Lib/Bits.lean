module

public import Machine.Proofs.Lib.Arith

@[expose] public section

namespace Machine.Lib

local notation "nbits" => Spec.Modarith.bits

def bitsPer (sa : Nat) : Nat := 4 * (sa + 1) + 3

def BitsInv (s : State) (tmp A per c0 k : Nat) (s' : State) : Prop :=
  ∃ E N : Nat,
    s'.regs tmp = .num E ∧ s'.regs (tmp + 1) = .num N ∧ s'.regs (tmp + 2) = .num 2 ∧
    s'.regs (tmp + 3) = .num 1 ∧ s'.regs (tmp + 4) = .num 0 ∧
    (∀ q < tmp, s'.regs q = s.regs q) ∧ s'.tables = s.tables ∧ s'.io = s.io ∧
    N + nbits E = nbits A ∧ E ≤ A ∧ nbits E ≤ k ∧ s'.cost + nbits E * per ≤ c0

theorem bits_step {s s' : State} {tmp A sa c0 k : Nat}
    (hsA : ∀ n ≤ A, (Val.num n).size ≤ sa) (hbA : nbits A ≤ 8 * sa)
    (h : BitsInv s tmp A (bitsPer sa) c0 (k + 1) s') (hc : s'.regs tmp ≠ .num 0) :
    WP (bitsBody tmp) (s'.paid 1) (BitsInv s tmp A (bitsPer sa) c0 k) := by
  obtain ⟨E, N, hE, hN, h2, h1, hz, hregs, htab, hio, hNE, hEA, hEk, hcost⟩ := h
  have hE0 : E ≠ 0 := by rintro rfl; exact hc hE
  have hbE := bits_div_two hE0
  have hsE := hsA E hEA
  have hb1 : 1 ≤ nbits E := by have := bits_eq_zero (n := E); omega
  have hsN : (Val.num N).size ≤ sa + 1 := size_le_of_le_eight_mul (by omega)
  have hsN1 : (Val.num (N + 1)).size ≤ sa + 1 := size_le_of_le_eight_mul (by omega)
  unfold bitsBody
  mstep; msimp; simp only [hE, h2, toNat_num]
  mstep; msimp; simp only [hN, h1, toNat_num]
  refine ⟨E / 2, N + 1, by msimp, by msimp, by msimp; exact h2, by msimp; exact h1,
    by msimp; exact hz, fun q hq => by msimp; exact hregs q hq, by msimp; exact htab,
    by msimp; exact hio, by omega, le_trans (Nat.div_le_self _ _) hEA, by omega, ?_⟩
  msimp
  simp only [linear, List.sum_cons, List.sum_nil, size_num_two, size_num_one]
  rw [← hbE, Nat.add_mul, Nat.one_mul] at hcost
  unfold bitsPer at hcost ⊢
  nlinarith

theorem bits_spec {dst a tmp : Nat} (s : State) (hdst : dst < tmp) (ha : a < tmp) :
    Computes (bits dst a tmp) tmp [(dst, .num (Spec.Modarith.bits (s.regs a).toNat))]
      (bitsCost (s.regs a).size) s := by
  generalize hA : (s.regs a).toNat = A
  generalize hsa : (s.regs a).size = sa
  have hsA : ∀ n ≤ A, (Val.num n).size ≤ sa := fun n h => by
    rw [← hsa]; exact le_trans (size_num_mono (hA ▸ h)) (size_toNat_le _)
  have hbA : nbits A ≤ 8 * sa := le_trans (bits_le_size A) (by have := hsA A le_rfl; omega)
  have hper : nbits A * bitsPer sa ≤ 8 * sa * bitsPer sa := Nat.mul_le_mul_right _ hbA
  let c0 := s.cost + (2 * sa + 9) + nbits A * bitsPer sa
  have fin : ∀ s' k, BitsInv s tmp A (bitsPer sa) c0 k s' →
      (s'.regs tmp = .num 0 ∨ k = 0) → ∀ c, c ≤ 1 →
      WP (seqs [.op dst .add [tmp + 1, tmp + 4]]) (s'.paid c)
        (Post tmp [(dst, .num (nbits A))] (bitsCost sa) s) := by
    rintro s' k ⟨E, N, hE, hN, h2, h1, hz, hregs, htab, hio, hNE, hEA, hEk, hcost⟩ hend c hc
    have hE0 : E = 0 := by
      rcases hend with h | h
      · rw [hE] at h; injection h
      · subst h; exact bits_eq_zero.1 (by omega)
    subst hE0
    have hb0 : nbits 0 = 0 := bits_eq_zero.2 rfl
    have hsN : (Val.num N).size ≤ sa + 1 := size_le_of_le_eight_mul (by omega)
    mstep
    msimp
    simp only [hN, hz, toNat_num, Nat.add_zero]
    refine ⟨fun q hq hq' => ?_, by simp [htab], by simp [hio], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq'
      simp [Function.update_of_ne hq', hregs q hq]
    · rw [hb0, Nat.add_zero] at hNE
      simp [hNE]
    · simp only [State.set_cost, State.paid_cost, linear, List.sum_cons, List.sum_nil,
        size_num_zero]
      simp only [hb0, Nat.zero_mul, Nat.add_zero] at hcost
      simp only [c0] at hcost
      unfold bitsCost bitsPer at *
      nlinarith
  unfold Computes bits
  simp only []
  mstep; mstep; mstep; mstep; mstep
  refine wp_seqs_cons (List.cons_ne_nil _ _) ?_
  refine wp_loop (BitsInv s tmp A (bitsPer sa) c0) ?_ (fun s' h => by
      have := fin s' 0 h (.inr rfl) 0 (by omega); rwa [State.paid_zero] at this)
    (fun k s' h hc => fin s' (k + 1) h (.inl hc) 1 le_rfl)
    (fun k s' h hc => bits_step hsA hbA h hc)
  simp only [BitsInv]
  msimp
  simp only [toNat_num, hA, hsa, Nat.add_zero, Nat.zero_add]
  refine ⟨_, _, rfl, rfl, by msimp, by msimp, by msimp, fun q hq => by msimp, trivial, trivial,
    Nat.zero_add _, le_rfl, bits_le_self A, ?_⟩
  simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, size_num_one, size_num_two, c0]
  have := hsA A le_rfl
  omega

end Machine.Lib
