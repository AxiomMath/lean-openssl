module

import all RsaPss.Proofs.Euf.SignStep
import RsaPss.Proofs.Euf.FlagBound
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

open OracleSpec OracleComp OracleComp.ProgramLogic
open scoped ENNReal

namespace RsaPss.Proofs.Euf

open Reduction

noncomputable def pot (u : ℝ≥0∞) (j t : ℕ) : ℝ≥0∞ :=
  (1 + 256 * u) ^ j * ((1 + 255 * u) / (1 + 256 * u)) ^ t

section Pot

variable {u : ℝ≥0∞}

theorem pot_le_succ (j t : ℕ) : pot u j t ≤ pot u (j + 1) t := by
  unfold pot
  gcongr
  · exact le_self_add
  · omega

theorem pot_mono (t : ℕ) : Monotone fun j => pot u j t :=
  monotone_nat_of_le_succ fun j => pot_le_succ j t

theorem one_le_pot_zero (j : ℕ) : 1 ≤ pot u j 0 := by
  simp only [pot, pow_zero, mul_one]
  exact one_le_pow₀ le_self_add

theorem pot_step (hu : u ≠ ⊤) {s q : ℝ≥0∞} (hsq : s + q = 1) (hq : q ≤ 255 / 256) (j t : ℕ) :
    s * pot u j t + q * pot u (j + 1) t ≤ pot u (j + 1) (t + 1) := by
  set A : ℝ≥0∞ := 1 + 256 * u
  set B : ℝ≥0∞ := 1 + 255 * u
  have hA0 : A ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_self_add)
  have hAt : A ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by norm_num) hu⟩
  have h1 : pot u (j + 1) t = A * pot u j t := by simp only [pot, A, pow_succ]; ring
  have h2 : pot u (j + 1) (t + 1) = pot u j t * (A * (B / A)) := by
    simp only [pot, A, B, pow_succ]; ring
  have hq256 : q * 256 ≤ 255 := by
    calc q * 256 ≤ 255 / 256 * 256 := by gcongr
      _ = 255 := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  have key : s + q * A ≤ B := by
    calc s + q * A = (s + q) + q * 256 * u := by simp only [A]; ring
      _ ≤ 1 + 255 * u := by rw [hsq]; gcongr
  rw [h1, h2, ENNReal.mul_div_cancel hA0 hAt]
  calc s * pot u j t + q * (A * pot u j t) = pot u j t * (s + q * A) := by ring
    _ ≤ pot u j t * B := by gcongr

def TryOk (n e c : ℕ) : Prop := 0 < n ∧ RepOk n e c ∧ failProb n e c ≤ 255 / 256

theorem wp_sampleRep_pot (hu : u ≠ ⊤) (n e c : ℕ) (hq : TryOk n e c) (j t : ℕ) :
    wp (sampleRep n e c t) (fun o => pot u j o.2) ≤ pot u (j + 1) t := by
  induction t with
  | zero =>
    simp only [sampleRep, wp_pure]
    exact pot_le_succ j 0
  | succ t ih =>
    rw [wp_sampleRep_succ hq.1 hq.2.1]
    calc 2 * (∑ x ∈ validTries n e c, pot u j t) / (n - 1 + 1 : ℕ) +
          failProb n e c * wp (sampleRep n e c t) (fun o => pot u j o.2)
        = 2 * ((validTries n e c).card : ℝ≥0∞) / (n - 1 + 1 : ℕ) * pot u j t +
          failProb n e c * wp (sampleRep n e c t) (fun o => pot u j o.2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp only [ENNReal.div_eq_inv_mul]
          ring
      _ ≤ 2 * ((validTries n e c).card : ℝ≥0∞) / (n - 1 + 1 : ℕ) * pot u j t +
          failProb n e c * pot u (j + 1) t := by gcongr
      _ ≤ pot u (j + 1) (t + 1) :=
          pot_step hu (by rw [add_comm]; exact failProb_add hq.1 hq.2.1) hq.2.2 j t

end Pot

section Run

variable {ι : Type} {spec : OracleSpec ι} {σ : Type}

theorem wp_simulateQ_pot (impl : QueryImpl spec (StateT σ ProbComp)) (Φ : ℕ → σ → ℝ≥0∞)
    (cnt g : ι → ℕ) (hΦ : ∀ j s, Φ j s ≤ Φ (j + 1) s)
    (hpot : ∀ t j s, wp ((impl t).run s) (fun w => Φ j w.2) ≤ Φ (j + cnt t) s)
    {α : Type} (oa : OracleComp spec α) :
    ∀ {J G : ℕ}, WBound cnt g oa J G → ∀ j s,
      wp ((simulateQ impl oa).run s) (fun w => Φ j w.2) ≤ Φ (j + J) s := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro J G _ j s
    simp only [simulateQ_pure, StateT.run_pure, wp_pure]
    exact monotone_nat_of_le_succ (fun j => hΦ j s) (Nat.le_add_right j J)
  | query_bind t k ih =>
    intro J G hb j s
    rw [WBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨⟨hc, -⟩, hk⟩ := hb
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, wp_bind]
    calc wp ((impl t).run s) (fun w => wp ((simulateQ impl (k w.1)).run w.2) (fun w => Φ j w.2))
        ≤ wp ((impl t).run s) (fun w => Φ (j + (J - cnt t)) w.2) :=
          wp_mono _ fun w => ih w.1 (hk w.1) j w.2
      _ ≤ Φ (j + (J - cnt t) + cnt t) s := hpot t _ s
      _ = Φ (j + J) s := by congr 1; omega

end Run

section Handlers

variable {L : ℕ} (n e yStar : ℕ) {u : ℝ≥0∞} (hu : u ≠ ⊤)
  (hY : TryOk n e yStar) (h1 : TryOk n e 1)

theorem wp_embCont (T : Table L) (X : List UInt8) (o : Option (ℕ × ℕ) × ℕ) (j : ℕ) :
    wp (embCont L n T X o) (fun w => pot u j w.2.2) = pot u j o.2 := by
  rcases o with ⟨_ | ⟨x, y⟩, t⟩ <;> simp [embCont]

theorem wp_sigCont (salt : Vector UInt8 L) (y : Vector UInt8 L × (Table L × ℕ))
    (o : Option (ℕ × ℕ) × ℕ) (j : ℕ) :
    wp (sigCont L n salt y o) (fun w => pot u j w.2.2) = pot u j o.2 := by
  rcases o with ⟨_ | ⟨x, yy⟩, t⟩ <;> simp [sigCont]

include hu hY in
theorem wp_hashImpl_pot (X : List UInt8) (j : ℕ) (T : Table L × ℕ) :
    wp ((hashImpl L n e yStar X).run T) (fun w => pot u j w.2.2) ≤ pot u (j + 1) T.2 := by
  classical
  obtain ⟨T, t⟩ := T
  cases hX : lookup T X with
  | some v =>
    rw [hashImpl_run_some L n e yStar t hX, wp_pure]
    exact pot_le_succ j t
  | none =>
    cases hM : isMPrime L X with
    | false =>
      rw [hashImpl_run_plain L n e yStar t hX hM]
      simp only [wp_bind, wp_pure, wp_const]
      exact pot_le_succ j t
    | true =>
      rw [hashImpl_run_prog L n e yStar t hX hM, wp_bind]
      simp only [wp_embCont]
      exact wp_sampleRep_pot hu n e yStar hY j t

theorem wp_hashImpl_plain (X : List UInt8) (hM : isMPrime L X = false) (j : ℕ) (T : Table L × ℕ) :
    wp ((hashImpl L n e yStar X).run T) (fun w => pot u j w.2.2) = pot u j T.2 := by
  classical
  obtain ⟨T, t⟩ := T
  cases hX : lookup T X with
  | some v => rw [hashImpl_run_some L n e yStar t hX, wp_pure]
  | none =>
    rw [hashImpl_run_plain L n e yStar t hX hM]
    simp only [wp_bind, wp_pure, wp_const]

include hu hY h1 in
theorem wp_signImpl_pot (M : List UInt8) (j : ℕ) (T : Table L × ℕ) :
    wp ((signImpl L n e yStar M).run T) (fun w => pot u j w.2.2) ≤ pot u (j + 2) T.2 := by
  rw [signImpl_run, wp_bind]
  refine (wp_mono _ fun salt => ?_).trans_eq (wp_const _ _)
  rw [wp_bind]
  refine (wp_mono _ fun y => ?_).trans (wp_hashImpl_pot n e yStar hu hY M (j + 1) T)
  rw [wp_bind]
  simp only [wp_sigCont]
  exact wp_sampleRep_pot hu n e 1 h1 j y.2.2

omit hu hY h1

theorem sampleRep_tries_le (c t : ℕ) : ∀ o ∈ support (sampleRep n e c t), o.2 ≤ t := by
  induction t with
  | zero => intro o ho; simp [sampleRep] at ho; simp [ho]
  | succ t ih =>
    intro o ho
    simp only [sampleRep, mem_support_bind_iff] at ho
    obtain ⟨x, -, ho⟩ := ho
    split at ho
    · simp only [support_pure, Set.mem_singleton_iff] at ho; subst ho; simp
    · split at ho
      · simp only [support_pure, Set.mem_singleton_iff] at ho; subst ho; simp
      · exact (ih o ho).trans (Nat.le_succ t)

theorem hashImpl_tries_le (X : List UInt8) (T : Table L × ℕ) :
    ∀ z ∈ support ((hashImpl L n e yStar X).run T), z.2.2 ≤ T.2 := by
  classical
  obtain ⟨T, t⟩ := T
  intro z hz
  cases hX : lookup T X with
  | some v =>
    rw [hashImpl_run_some L n e yStar t hX] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
  | none =>
    cases hM : isMPrime L X with
    | false =>
      rw [hashImpl_run_plain L n e yStar t hX hM] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨v, -, rfl⟩ := hz; exact le_rfl
    | true =>
      rw [hashImpl_run_prog L n e yStar t hX hM, mem_support_bind_iff] at hz
      obtain ⟨o, ho, hz⟩ := hz
      refine le_trans ?_ (sampleRep_tries_le n e yStar t o ho)
      rcases o with ⟨_ | ⟨x, y⟩, t'⟩ <;>
        simp only [embCont, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz <;>
        obtain ⟨_, -, rfl⟩ := hz <;> exact le_rfl

theorem signImpl_tries_le (M : List UInt8) (T : Table L × ℕ) :
    ∀ z ∈ support ((signImpl L n e yStar M).run T), z.2.2 ≤ T.2 := by
  intro z hz
  rw [signImpl_run] at hz
  simp only [mem_support_bind_iff] at hz
  obtain ⟨salt, -, y, hy, o, ho, hz⟩ := hz
  refine le_trans ?_ ((sampleRep_tries_le n e 1 _ o ho).trans (hashImpl_tries_le n e yStar M T y hy))
  rcases o with ⟨_ | ⟨x, yy⟩, t'⟩
  · simp only [sigCont, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
  · simp only [sigCont, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz; exact le_rfl

theorem redO_tries_le (t : (ForgerOracles L).Domain) (T : Table L × ℕ) :
    ∀ z ∈ support (((roImpl L n e yStar + signImpl L n e yStar) t).run T), z.2.2 ≤ T.2 := by
  rcases t with (k | X) | M
  · intro z hz
    change z ∈ support ((liftM (unifSpec.query k) : StateT (Table L × ℕ) ProbComp _).run T) at hz
    have hT : (liftM (unifSpec.query k) : StateT (Table L × ℕ) ProbComp _).run T =
        (fun v => (v, T)) <$> (liftM (unifSpec.query k) : ProbComp _) := by simp
    rw [hT, support_map] at hz
    obtain ⟨v, -, rfl⟩ := hz; exact le_rfl
  · exact hashImpl_tries_le n e yStar X T
  · exact signImpl_tries_le n e yStar M T

def cntO : (ForgerOracles L).Domain → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

include hu hY h1 in
theorem wp_redO_pot (t : (ForgerOracles L).Domain) (j : ℕ) (T : Table L × ℕ) :
    wp (((roImpl L n e yStar + signImpl L n e yStar) t).run T) (fun w => pot u j w.2.2) ≤
      pot u (j + cntO t) T.2 := by
  rcases t with (k | X) | M
  · change wp ((liftM (unifSpec.query k) : StateT (Table L × ℕ) ProbComp _).run T) _ ≤ _
    have hT : (liftM (unifSpec.query k) : StateT (Table L × ℕ) ProbComp _).run T =
        (fun v => (v, T)) <$> (liftM (unifSpec.query k) : ProbComp _) := by simp
    rw [hT, wp_map]
    simp only [Function.comp_def, wp_const, cntO, add_zero, le_refl]
  · exact wp_hashImpl_pot n e yStar hu hY X j T
  · exact wp_signImpl_pot n e yStar hu hY h1 M j T

end Handlers

section Real

noncomputable def budgetRate (k P : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Nat.sqrt (k * 7 / 10) + 1 : ℝ) / (256 * (Nat.sqrt P + 1)))

theorem budgetRate_ne_top (k P : ℕ) : budgetRate k P ≠ ⊤ := ENNReal.ofReal_ne_top

theorem pot_tryBudget_le (k P : ℕ) : pot (budgetRate k P) P (tryBudget k P) ≤ 1 / 2 ^ k := by
  set a : ℝ := Nat.sqrt (k * 7 / 10) + 1
  set b : ℝ := Nat.sqrt P + 1
  have ha : 1 ≤ a := by simp only [a]; linarith [(Nat.cast_nonneg (Nat.sqrt k) : (0 : ℝ) ≤ _)]
  have hb : 1 ≤ b := by simp only [b]; linarith [(Nat.cast_nonneg (Nat.sqrt P) : (0 : ℝ) ≤ _)]
  have hk : (k : ℝ) * Real.log 2 < a ^ 2 := by
    have h1 := Nat.lt_succ_sqrt' (k * 7 / 10)
    have h2 : k * 7 < 10 * (k * 7 / 10 + 1) := by omega
    have h3 : (k * 7 / 10 : ℕ) + 1 ≤ (Nat.sqrt (k * 7 / 10) + 1) ^ 2 := h1
    have h4 : ((k * 7 : ℕ) : ℝ) < 10 * (((k * 7 / 10 : ℕ) : ℝ) + 1) := by exact_mod_cast h2
    have h5 : ((k * 7 / 10 : ℕ) : ℝ) + 1 ≤ a ^ 2 := by simp only [a]; exact_mod_cast h3
    have hl := Real.log_two_lt_d9
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast at h4
    nlinarith
  have hP : (P : ℝ) ≤ b ^ 2 := by
    have := (Nat.lt_succ_sqrt' P).le
    simp only [b]; exact_mod_cast this
  have hT : ((tryBudget k P : ℕ) : ℝ) = 256 * (a + b) ^ 2 := by
    simp only [tryBudget, a, b]; push_cast; ring
  set ur : ℝ := a / (256 * b)
  have hur : 0 ≤ ur := by positivity
  set A : ℝ := 1 + a / b
  set x : ℝ := a / (256 * (a + b))
  have hA : 0 < A := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hratio : (1 + 255 * ur) / A = 1 - x := by
    simp only [ur, A, x]; field_simp; ring
  have hpot : pot (budgetRate k P) P (tryBudget k P) =
      ENNReal.ofReal (A ^ P * (1 - x) ^ tryBudget k P) := by
    have e1 : 1 + 256 * budgetRate k P = ENNReal.ofReal A := by
      rw [show A = 1 + 256 * ur by simp only [A, ur]; field_simp, ENNReal.ofReal_add zero_le_one
        (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      rfl
    have e2 : 1 + 255 * budgetRate k P = ENNReal.ofReal (1 + 255 * ur) := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      rfl
    rw [pot, e1, e2, ← ENNReal.ofReal_div_of_pos hA, hratio, ← ENNReal.ofReal_pow hA.le,
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  have hAexp : A ^ P ≤ Real.exp (P * (a / b)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hA.le (by linarith [Real.add_one_le_exp (a / b)]) P
  have hxexp : (1 - x) ^ tryBudget k P ≤ Real.exp (tryBudget k P * (-x)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) _
  have hexp1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hPab : (P : ℝ) * (a / b) ≤ a * b := by
    calc (P : ℝ) * (a / b) ≤ b ^ 2 * (a / b) := by gcongr
      _ = a * b := by field_simp
  have hTx : (tryBudget k P : ℝ) * x = a * (a + b) := by
    rw [hT]; simp only [x]; field_simp
  have hreal : A ^ P * (1 - x) ^ tryBudget k P ≤ (1 / 2) ^ k := by
    calc A ^ P * (1 - x) ^ tryBudget k P
        ≤ Real.exp (P * (a / b)) * Real.exp (tryBudget k P * (-x)) := by
          gcongr
      _ = Real.exp (P * (a / b) - tryBudget k P * x) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (k * (-Real.log 2)) := by
          gcongr
          rw [hTx]; nlinarith
      _ = Real.exp (-Real.log 2) ^ k := Real.exp_nat_mul _ _
      _ = (1 / 2) ^ k := by rw [hexp1]
  rw [hpot]
  calc ENNReal.ofReal (A ^ P * (1 - x) ^ tryBudget k P) ≤ ENNReal.ofReal ((1 / 2) ^ k) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = 1 / 2 ^ k := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div, one_div, ENNReal.inv_pow]

end Real

end RsaPss.Proofs.Euf
