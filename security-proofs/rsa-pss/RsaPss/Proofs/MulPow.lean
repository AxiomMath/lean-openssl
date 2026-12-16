module

public import Machine.Proofs.Lib.PowMod

@[expose] public section

namespace RsaPss.Proofs.MulPow

open Machine Machine.Lib

local notation "nbits" => Spec.Modarith.bits

def popc (n : Nat) : Nat := if n = 0 then 0 else n % 2 + popc (n / 2)
termination_by n
decreasing_by omega

theorem popc_zero : popc 0 = 0 := by rw [popc]; simp

theorem popc_succ {n : Nat} (h : n ≠ 0) : popc n = n % 2 + popc (n / 2) := by
  rw [popc, if_neg h]

theorem popc_le_bits (n : Nat) : popc n ≤ nbits n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; simp [popc_zero]
    · rw [popc_succ h, ← bits_div_two h]
      have := ih (n / 2) (by omega)
      omega

def mulPowBody (m tmp : Nat) : Stmt :=
  let x := tmp; let r := tmp + 1; let e := tmp + 2; let t := tmp + 3; let two := tmp + 4
  seqs [.op t .mod [e, two], .ite t (seqs [.op r .mul [r, x], .op r .mod [r, m]]) .skip,
    .op e .div [e, two], .ite e (seqs [.op x .mul [x, x], .op x .mod [x, m]]) .skip]

def mulPowMod (dst c a b m tmp : Nat) : Stmt :=
  let x := tmp; let r := tmp + 1; let e := tmp + 2; let t := tmp + 3
  let two := tmp + 4; let z := tmp + 5
  seqs [.const z (.num 0), .const two (.num 2),
    .op x .add [a, z], .op r .add [c, z], .op e .add [b, z],
    .loop e e (mulPowBody m tmp),
    .op t .lt [z, b],
    .ite t (.op dst .add [r, z]) (.op dst .mod [r, m])]

def mulModPrice (S sm : Nat) : Nat := (S + 1) * (S + 1) + (2 * S + 1) * (sm + 1)

def mulPowCost (sc sa sb bb pc sm : Nat) : Nat :=
  (if bb = 0 then (sc + 1) * (sm + 1) else (pc + (bb - 1)) * mulModPrice (max (max sc sa) sm) sm) +
    bb * (4 * sb + 9) + 2 * (sc + sa) + 3 * sb + 2 * max (max sc sa) sm + 20

theorem mulModPrice_mono {S S' sm : Nat} (h : S ≤ S') : mulModPrice S sm ≤ mulModPrice S' sm := by
  unfold mulModPrice
  have := Nat.mul_le_mul (show S + 1 ≤ S' + 1 by omega) (show S + 1 ≤ S' + 1 by omega)
  have := Nat.mul_le_mul_right (sm + 1) (show 2 * S + 1 ≤ 2 * S' + 1 by omega)
  omega

theorem mulPowCost_mono {sc sa sc' sa' sb bb pc sm : Nat} (hc : sc ≤ sc') (ha : sa ≤ sa') :
    mulPowCost sc sa sb bb pc sm ≤ mulPowCost sc' sa' sb bb pc sm := by
  unfold mulPowCost
  have hS : max (max sc sa) sm ≤ max (max sc' sa') sm := by omega
  have h1 := mulModPrice_mono (sm := sm) hS
  have h2 := Nat.mul_le_mul_left (pc + (bb - 1)) h1
  have h3 := Nat.mul_le_mul_right (sm + 1) (show sc + 1 ≤ sc' + 1 by omega)
  split <;> omega

theorem mulModPrice_mono2 {S S' sm sm' : Nat} (h : S ≤ S') (hm : sm ≤ sm') :
    mulModPrice S sm ≤ mulModPrice S' sm' := by
  unfold mulModPrice
  have := Nat.mul_le_mul (show S + 1 ≤ S' + 1 by omega) (show S + 1 ≤ S' + 1 by omega)
  have := Nat.mul_le_mul (show 2 * S + 1 ≤ 2 * S' + 1 by omega) (show sm + 1 ≤ sm' + 1 by omega)
  omega

theorem mulPowCost_le {sc sa sb bb pc sm sc' sa' sb' bb' sm' : Nat} (hc : sc ≤ sc') (ha : sa ≤ sa')
    (hb : sb ≤ sb') (hbb : bb ≤ bb') (hpc : pc ≤ bb) (hm : sm ≤ sm') :
    mulPowCost sc sa sb bb pc sm ≤ mulPowCost sc' sa' sb' bb' bb' sm' := by
  unfold mulPowCost
  have hS : max (max sc sa) sm ≤ max (max sc' sa') sm' := by omega
  have h1 := mulModPrice_mono2 hS hm
  have h4 := Nat.mul_le_mul hbb (show 4 * sb + 9 ≤ 4 * sb' + 9 by omega)
  have h5 : (sc' + 1) * (sm' + 1) ≤ mulModPrice (max (max sc' sa') sm') sm' := by
    unfold mulModPrice
    have := Nat.mul_le_mul (show sc' + 1 ≤ max (max sc' sa') sm' + 1 by omega)
      (show sm' + 1 ≤ max (max sc' sa') sm' + 1 by omega)
    omega
  have h3 := Nat.mul_le_mul_right (sm + 1) (show sc + 1 ≤ sc' + 1 by omega)
  have h3' := Nat.mul_le_mul_left (sc' + 1) (show sm + 1 ≤ sm' + 1 by omega)
  split <;> split
  · omega
  · have := Nat.le_mul_of_pos_left (mulModPrice (max (max sc' sa') sm') sm')
      (show 0 < bb' + (bb' - 1) by omega)
    omega
  · omega
  · have := Nat.mul_le_mul (show pc + (bb - 1) ≤ bb' + (bb' - 1) by omega) h1
    omega

def MulInv (s : State) (tmp A B C M S mm O c0 k : Nat) (s' : State) : Prop :=
  ∃ X R E : Nat,
    s'.regs tmp = .num X ∧ s'.regs (tmp + 1) = .num R ∧ s'.regs (tmp + 2) = .num E ∧
    s'.regs (tmp + 4) = .num 2 ∧ s'.regs (tmp + 5) = .num 0 ∧
    (∀ q < tmp, s'.regs q = s.regs q) ∧ s'.tables = s.tables ∧ s'.io = s.io ∧
    (Val.num X).size ≤ S ∧ (Val.num R).size ≤ S ∧ (R < M ∨ R = C ∧ (E = 0 → B = 0)) ∧
    (E = B → R = C) ∧
    E ≤ B ∧ nbits E ≤ k ∧ R * X ^ E % M = C * A ^ B % M ∧
    s'.cost + (popc E + (nbits E - 1)) * mm + nbits E * O ≤ c0

theorem mulMod_price_le {sR sX sP S sm : Nat} (hR : sR ≤ S) (hX : sX ≤ S) (hP : sP ≤ sR + sX) :
    (sR + 1) * (sX + 1) + (sP + 1) * (sm + 1) ≤ mulModPrice S sm := by
  unfold mulModPrice
  have p1 : (sR + 1) * (sX + 1) ≤ (S + 1) * (S + 1) := Nat.mul_le_mul (by omega) (by omega)
  have p2 : (sP + 1) * (sm + 1) ≤ (2 * S + 1) * (sm + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

set_option maxHeartbeats 1000000 in
theorem mulPow_step {s s' : State} {m tmp A B C M S sb sm c0 k : Nat} (hm : m < tmp)
    (hM : (s.regs m).toNat = M) (hsm : (s.regs m).size = sm) (hM0 : 0 < M) (hmS : sm ≤ S)
    (hsM : ∀ n < M, (Val.num n).size ≤ sm) (hsB : ∀ n ≤ B, (Val.num n).size ≤ sb)
    (h : MulInv s tmp A B C M S (mulModPrice S sm) (4 * sb + 9) c0 (k + 1) s')
    (hc : s'.regs (tmp + 2) ≠ .num 0) :
    WP (mulPowBody m tmp) (s'.paid 1)
      (MulInv s tmp A B C M S (mulModPrice S sm) (4 * sb + 9) c0 k) := by
  obtain ⟨X, R, E, hX, hR, hE, h2, hz, hregs, htab, hio, hsX, hsR, hRM, -, hEB, hEk, hinv,
    hcost⟩ := h
  have hE0 : E ≠ 0 := by rintro rfl; exact hc hE
  have hm' : s'.regs m = s.regs m := hregs m hm
  have hsE := hsB E hEB
  have hbE := bits_div_two hE0
  have hpE := popc_succ hE0
  have q1 := size_mul_le R X
  have q2 := size_mul_le X X
  have hXX : (Val.num (X * X % M)).size ≤ S := le_trans (hsM _ (Nat.mod_lt _ hM0)) hmS
  have hRX : (Val.num (R * X % M)).size ≤ S := le_trans (hsM _ (Nat.mod_lt _ hM0)) hmS
  have pRX := mulMod_price_le (sm := sm) hsR hsX q1
  have pXX := mulMod_price_le (sm := sm) hsX hsX q2
  have hdiv : E / 2 ≤ B := le_trans (Nat.div_le_self _ _) hEB
  unfold mulPowBody
  simp only []
  mstep
  msimp
  simp only [hE, h2, toNat_num]
  refine wp_seqs_cons (List.cons_ne_nil _ _) (wp_ite ?_ ?_) <;> intro hbit <;>
    simp (disch := omega) only [State.paid_regs, State.set_regs, Function.update_self,
      Function.update_of_ne, ne_eq, Val.num.injEq] at hbit
  ·
    have hodd : E % 2 = 1 := by omega
    mstep; msimp; simp only [hR, hX, toNat_num]
    mstep; msimp; simp only [hm', hM, toNat_num]
    mstep; msimp; simp only [hE, h2, toNat_num]
    have hE2 : E = 2 * (E / 2) + 1 := by omega
    refine wp_seqs_one (wp_ite ?_ ?_) <;> intro hsq <;>
      simp (disch := omega) only [State.paid_regs, State.set_regs, Function.update_self,
        Function.update_of_ne, ne_eq, Val.num.injEq] at hsq
    ·
      mstep; msimp; simp only [hX, toNat_num]
      mstep; msimp; simp only [hm', hM, toNat_num]
      refine ⟨X * X % M, R * X % M, E / 2, by msimp, by msimp, by msimp, by msimp; exact h2,
        by msimp; exact hz, fun q hq => by msimp; exact hregs q hq, by msimp; exact htab,
        by msimp; exact hio, hXX, hRX, Or.inl (Nat.mod_lt _ hM0), fun h => absurd h (by omega), hdiv, by omega, ?_, ?_⟩
      · have h := (Nat.mod_modEq (R * X) M).mul ((Nat.mod_modEq (X * X) M).pow (E / 2))
        have e : R * X * (X * X) ^ (E / 2) = R * X ^ E := by
          conv_rhs => rw [hE2]
          ring
        rw [e] at h
        exact h.trans hinv
      · msimp
        simp only [size_num_two, hsm]
        have hb2 : nbits (E / 2) ≠ 0 := fun h0 => hsq (bits_eq_zero.1 h0)
        rw [hpE, ← hbE] at hcost
        have e1 : (E % 2 + popc (E / 2) + (nbits (E / 2) + 1 - 1)) * mulModPrice S sm =
            mulModPrice S sm + mulModPrice S sm +
              (popc (E / 2) + (nbits (E / 2) - 1)) * mulModPrice S sm := by
          rw [hodd, show nbits (E / 2) + 1 - 1 = (nbits (E / 2) - 1) + 1 by omega]; ring
        rw [e1, Nat.add_mul] at hcost
        nlinarith
    ·
      mstep
      refine ⟨X, R * X % M, E / 2, by msimp; exact hX, by msimp, by msimp, by msimp; exact h2,
        by msimp; exact hz, fun q hq => by msimp; exact hregs q hq, by msimp; exact htab,
        by msimp; exact hio, hsX, hRX, Or.inl (Nat.mod_lt _ hM0), fun h => absurd h (by omega), hdiv, by omega, ?_, ?_⟩
      · rw [hsq, pow_zero, mul_one, Nat.mod_mod]
        have hE1 : E = 1 := by omega
        rw [← hinv, hE1, pow_one]
      · msimp
        simp only [size_num_two, hsm]
        rw [hpE, ← hbE] at hcost
        simp only [hsq, hodd, popc_zero, bits_eq_zero.2 rfl, Nat.zero_sub, Nat.add_zero,
          Nat.zero_mul, Nat.zero_add, Nat.sub_self, Nat.one_mul] at hcost ⊢
        nlinarith
  ·
    have hev : E % 2 = 0 := by omega
    mstep
    mstep; msimp; simp only [hE, h2, toNat_num]
    have hE2 : E = 2 * (E / 2) := by omega
    have hsq : E / 2 ≠ 0 := by omega
    refine wp_seqs_one (wp_ite ?_ ?_) <;> intro hsq' <;>
      simp (disch := omega) only [State.paid_regs, State.set_regs, Function.update_self,
        Function.update_of_ne, ne_eq, Val.num.injEq] at hsq'
    · mstep; msimp; simp only [hX, toNat_num]
      mstep; msimp; simp only [hm', hM, toNat_num]
      refine ⟨X * X % M, R, E / 2, by msimp, by msimp; exact hR, by msimp, by msimp; exact h2,
        by msimp; exact hz, fun q hq => by msimp; exact hregs q hq, by msimp; exact htab,
        by msimp; exact hio, hXX, hsR, ?_, fun h => absurd h (by omega), hdiv, by omega, ?_, ?_⟩
      · rcases hRM with h | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, fun h0 => absurd h0 hsq⟩
      · have h := (Nat.ModEq.refl R).mul ((Nat.mod_modEq (X * X) M).pow (E / 2))
        have e : R * (X * X) ^ (E / 2) = R * X ^ E := by
          conv_rhs => rw [hE2]
          ring
        rw [e] at h
        exact h.trans hinv
      · msimp
        simp only [size_num_two, hsm]
        have hb2 : nbits (E / 2) ≠ 0 := fun h0 => hsq (bits_eq_zero.1 h0)
        rw [hpE, ← hbE, hev] at hcost
        have e1 : (0 + popc (E / 2) + (nbits (E / 2) + 1 - 1)) * mulModPrice S sm =
            mulModPrice S sm + (popc (E / 2) + (nbits (E / 2) - 1)) * mulModPrice S sm := by
          rw [show nbits (E / 2) + 1 - 1 = (nbits (E / 2) - 1) + 1 by omega]; ring
        rw [e1, Nat.add_mul] at hcost
        nlinarith
    · exact absurd hsq' hsq

theorem mulPowMod_spec {dst c a b m tmp : Nat} (s : State) (hdst : dst < tmp) (hc : c < tmp)
    (ha : a < tmp) (hb : b < tmp) (hm : m < tmp) (hm0 : 0 < (s.regs m).toNat) :
    Computes (mulPowMod dst c a b m tmp) tmp
      [(dst, .num ((s.regs c).toNat * (s.regs a).toNat ^ (s.regs b).toNat % (s.regs m).toNat))]
      (mulPowCost (s.regs c).size (s.regs a).size (s.regs b).size (nbits (s.regs b).toNat)
        (popc (s.regs b).toNat) (s.regs m).size) s := by
  generalize hA : (s.regs a).toNat = A
  generalize hB : (s.regs b).toNat = B
  generalize hCv : (s.regs c).toNat = C
  generalize hM : (s.regs m).toNat = M at hm0
  generalize hsa : (s.regs a).size = sa
  generalize hsb : (s.regs b).size = sb
  generalize hsc : (s.regs c).size = sc
  generalize hsm : (s.regs m).size = sm
  obtain ⟨S, hS⟩ : ∃ S, S = max (max sc sa) sm := ⟨_, rfl⟩
  have hSm : sm ≤ S := hS ▸ le_max_right _ _
  have hSa : sa ≤ S := hS ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hSc : sc ≤ S := hS ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hsM : ∀ n < M, (Val.num n).size ≤ sm := fun n h => by
    rw [← hsm]; exact le_trans (size_lt_le (hM ▸ h)) (size_toNat_le _)
  have hsB : ∀ n ≤ B, (Val.num n).size ≤ sb := fun n h => by
    rw [← hsb]; exact le_trans (size_num_mono (hB ▸ h)) (size_toNat_le _)
  have hsA : (Val.num A).size ≤ sa := by rw [← hsa, ← hA]; exact size_toNat_le _
  have hsC : (Val.num C).size ≤ sc := by rw [← hsc, ← hCv]; exact size_toNat_le _
  obtain ⟨mm, hmm⟩ : ∃ mm, mm = mulModPrice S sm := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = 4 * sb + 9 := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = s.cost + (2 * (sc + sa + sb) + 8) +
    ((popc B + (nbits B - 1)) * mm + nbits B * O) := ⟨_, rfl⟩
  have fin : ∀ s' k, MulInv s tmp A B C M S mm O c0 k s' →
      (s'.regs (tmp + 2) = .num 0 ∨ k = 0) → ∀ q, q ≤ 1 →
      WP (seqs [.op (tmp + 3) .lt [tmp + 5, b],
        .ite (tmp + 3) (.op dst .add [tmp + 1, tmp + 5]) (.op dst .mod [tmp + 1, m])]) (s'.paid q)
        (Post tmp [(dst, .num (C * A ^ B % M))]
          (mulPowCost sc sa sb (nbits B) (popc B) sm) s) := by
    rintro s' k ⟨X, R, E, hX, hR, hE, h2, hz, hregs, htab, hio, hsX, hsR, hRM, hRC, hEB, hEk,
      hinv, hcost⟩ hend q hq
    have hE0 : E = 0 := by
      rcases hend with h | h
      · rw [hE] at h; injection h
      · subst h; exact bits_eq_zero.1 (by omega)
    subst hE0
    simp only [pow_zero, mul_one] at hinv
    simp only [popc_zero, bits_eq_zero.2 rfl, Nat.zero_sub, Nat.add_zero, Nat.zero_mul,
      Nat.zero_add] at hcost
    have hb' : s'.regs b = s.regs b := hregs b hb
    have hm' : s'.regs m = s.regs m := hregs m hm
    have hbB : (s.regs b).toNat = B := hB
    mstep
    msimp
    simp only [hz, hb', toNat_num, hbB]
    refine wp_seqs_one (wp_ite ?_ ?_) <;> intro ht <;>
      simp (disch := omega) only [State.paid_regs, State.set_regs, Function.update_self,
        Function.update_of_ne, ne_eq, Val.num.injEq] at ht
    ·
      have hBpos : 0 < B := by by_contra h0; simp [show B = 0 by omega] at ht
      have hRlt : R < M := by
        rcases hRM with h | ⟨_, h⟩
        · exact h
        · exact absurd (h rfl) (by omega)
      mstep
      msimp
      simp only [hR, hz, toNat_num, Nat.add_zero]
      refine ⟨fun q' hq' hq'' => ?_, by simp [htab], by simp [hio], ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq''
        simp only [State.set_regs, State.paid_regs]
        rw [Function.update_of_ne hq'', Function.update_of_ne (by omega), hregs q' hq']
      · simp [← hinv, Nat.mod_eq_of_lt hRlt]
      · simp only [State.set_cost, State.paid_cost, linear, List.sum_cons, List.sum_nil,
          size_num_zero, Op.price]
        have hbits0 : nbits B ≠ 0 := fun h => by rw [bits_eq_zero] at h; omega
        have hlt1 : (Val.num (if 0 < B then 1 else 0)).size ≤ 1 := by split <;> simp
        simp only [mulPowCost, if_neg hbits0, ← hS, ← hmm, ← hO]
        have := hsB B le_rfl
        have : (Val.num R).size ≤ S := hsR
        omega
    ·
      have hB0 : B = 0 := by by_contra h0; simp [Nat.pos_of_ne_zero h0] at ht
      have hRC2 : R = C := hRC (by omega)
      mstep
      msimp
      simp only [hR, hm', hM, toNat_num]
      refine ⟨fun q' hq' hq'' => ?_, by simp [htab], by simp [hio], ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq''
        simp only [State.set_regs, State.paid_regs]
        rw [Function.update_of_ne hq'', Function.update_of_ne (by omega), hregs q' hq']
      · simp [hRC2, hB0]
      · simp only [State.set_cost, State.paid_cost, linear, List.sum_cons, List.sum_nil,
          size_num_zero, Op.price, hsm]
        subst hB0
        simp only [mulPowCost, bits_eq_zero.2 rfl, if_true, popc_zero, ← hS]
        simp only [hc0, popc_zero, bits_eq_zero.2 rfl, Nat.zero_sub, Nat.zero_add, Nat.zero_mul,
          Nat.add_zero] at hcost
        have hlt1 : (Val.num (if 0 < 0 then 1 else 0)).size ≤ 1 := by simp
        have hRs : (Val.num R).size ≤ sc := hRC2 ▸ hsC
        have hp : ((Val.num R).size + 1) * (sm + 1) ≤ (sc + 1) * (sm + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
  unfold Computes mulPowMod
  simp only []
  mstep; mstep; mstep; mstep; mstep
  refine wp_seqs_cons (List.cons_ne_nil _ _) ?_
  refine wp_loop (MulInv s tmp A B C M S mm O c0) ?_ (fun s' h => by
      have := fin s' 0 h (.inr rfl) 0 (by omega); rwa [State.paid_zero] at this)
    (fun k s' h hc => fin s' (k + 1) h (.inl hc) 1 le_rfl)
    (fun k s' h hc => by subst hmm hO; exact mulPow_step hm hM hsm hm0 hSm hsM hsB h hc)
  simp only [MulInv]
  msimp
  simp only [toNat_num, hA, hB, hCv, Nat.add_zero]
  refine ⟨_, _, _, rfl, rfl, rfl, by msimp, by msimp, fun q hq => by msimp, trivial, trivial,
    le_trans hsA hSa, le_trans hsC hSc,
    Or.inr ⟨rfl, fun h => h⟩, fun _ => rfl, le_rfl, bits_le_self B, rfl, ?_⟩
  simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, size_num_two]
  have := hsB B le_rfl
  rw [hc0]
  rw [← hsa, ← hsc, ← hsb] at *
  omega

end RsaPss.Proofs.MulPow
