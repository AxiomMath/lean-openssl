module

import all RsaPss.Proofs.Reduction
import VCVio.OracleComp.Constructions.UniformFinMeasure
import VCVio.OracleComp.EvalDist.Sum
import VCVio.EvalDist.ProbabilityBounds
import all IntegerEncoding

open OracleSpec OracleComp
open scoped ENNReal

namespace RsaPss.Proofs.Euf

open Reduction

variable (n e c : ℕ)

def repOf (x : ℕ) : ℕ := c * Nat.powMod x e n % n

noncomputable def validTries : Finset (Fin (n - 1 + 1)) :=
  Finset.univ.filter fun x => validRep n (repOf n e c x.val) = true

structure RepOk : Prop where
  inj : ∀ x < n, ∀ x' < n, repOf n e c x = repOf n e c x' → x = x'
  nOdd : n % 2 = 1
  eOdd : e % 2 = 1

noncomputable def failProb : ℝ≥0∞ :=
  ((Finset.univ.filter fun x : Fin (n - 1 + 1) =>
      validRep n (repOf n e c x.val) = false ∧ validRep n (n - repOf n e c x.val) = false).card :
    ℝ≥0∞) / (n - 1 + 1 : ℕ)

variable {n e c}

theorem repOf_lt (hn : 0 < n) (x : ℕ) : repOf n e c x < n := by
  unfold repOf; exact Nat.mod_lt _ hn

theorem repOf_zero (he : e % 2 = 1) : repOf n e c 0 = 0 := by
  unfold repOf
  rw [Nat.powMod_def, zero_pow (by omega)]
  simp

theorem repOf_flip (hn : 0 < n) (he : e % 2 = 1) (x : ℕ) (hx : x ≤ n) :
    repOf n e c (n - x) = (n - repOf n e c x) % n := by
  have hd : n ∣ c * (n - x) ^ e + c * x ^ e := by
    rw [← mul_add]
    have := Odd.nat_add_dvd_pow_add_pow (n - x) x (n := e) (Nat.odd_iff.2 he)
    rw [Nat.sub_add_cancel hx] at this
    exact Dvd.dvd.mul_left this c
  have e1 : ∀ z, repOf n e c z = c * z ^ e % n := fun z => by
    unfold repOf; rw [Nat.powMod_def, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [e1, e1]
  have h0 := (Nat.dvd_iff_mod_eq_zero ..).1 hd
  rw [Nat.add_mod] at h0
  have ha := Nat.mod_lt (c * (n - x) ^ e) hn
  have hb := Nat.mod_lt (c * x ^ e) hn
  generalize c * (n - x) ^ e % n = a at h0 ha ⊢
  generalize c * x ^ e % n = b at h0 hb ⊢
  by_cases hb0 : b = 0
  · subst hb0
    simp only [Nat.add_zero, Nat.mod_eq_of_lt ha] at h0
    subst h0; simp
  · have hab : a + b = n := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
      rcases k with _ | _ | k
      · omega
      · omega
      · nlinarith
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem not_valid_both (hodd : n % 2 = 1) {y : ℕ} (hy : y < n) (h : validRep n y = true) :
    validRep n (n - y) = false := by
  simp only [validRep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [validRep, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  right; omega

theorem validRep_lt {y : ℕ} (hn : 0 < n) (h : validRep n y = true) : y < n := by
  simp only [validRep, Bool.and_eq_true, decide_eq_true_eq] at h
  have : 2 ^ (Spec.Modarith.bits n - 1) ≤ n := by
    simp only [Spec.Modarith.bits, Nat.pos_iff_ne_zero.1 hn, ite_false, Nat.add_sub_cancel]
    exact (Nat.le_log2 (by omega)).1 le_rfl
  omega

theorem validRep_ne_zero {y : ℕ} (h : validRep n y = true) : y ≠ 0 := by
  rintro rfl; simp [validRep] at h

theorem sum_flipTries (hn : 0 < n) (h : RepOk n e c) (φ : ℕ × ℕ → ℝ≥0∞) :
    ∑ x ∈ (Finset.univ.filter fun x : Fin (n - 1 + 1) =>
        validRep n (repOf n e c x.val) = false ∧ validRep n (n - repOf n e c x.val) = true),
        φ ((n - x.val) % n, n - repOf n e c x.val) =
      ∑ x ∈ validTries n e c, φ (x.val, repOf n e c x.val) := by
  classical
  have hk : n - 1 + 1 = n := by omega
  let f : Fin (n - 1 + 1) → Fin (n - 1 + 1) := fun x => ⟨(n - x.val) % n,
    lt_of_lt_of_le (Nat.mod_lt _ hn) (by omega)⟩
  have hne : ∀ x : Fin (n - 1 + 1), validRep n (repOf n e c x.val) = true ∨
      validRep n (n - repOf n e c x.val) = true → x.val ≠ 0 := by
    intro x hx h0
    rw [h0, repOf_zero h.eOdd] at hx
    rcases hx with hx | hx
    · exact validRep_ne_zero hx rfl
    · have := validRep_lt hn hx; omega
  have hflip : ∀ x : Fin (n - 1 + 1), x.val ≠ 0 →
      repOf n e c (f x).val = n - repOf n e c x.val := by
    intro x hx0
    have hxn : x.val < n := by have := x.isLt; omega
    change repOf n e c ((n - x.val) % n) = _
    rw [Nat.mod_eq_of_lt (by omega), repOf_flip hn h.eOdd _ hxn.le]
    have := repOf_lt hn (c := c) (e := e) x.val
    by_cases hz : repOf n e c x.val = 0
    ·
      exfalso
      have := h.inj x.val hxn 0 hn (by rw [hz, repOf_zero h.eOdd])
      exact hx0 this
    · exact Nat.mod_eq_of_lt (by omega)
  have hff : ∀ x : Fin (n - 1 + 1), x.val ≠ 0 → f (f x) = x := by
    intro x hx0
    have hxn : x.val < n := by have := x.isLt; omega
    ext
    change (n - (n - x.val) % n) % n = x.val
    rw [Nat.mod_eq_of_lt (show n - x.val < n by omega), Nat.sub_sub_self hxn.le,
      Nat.mod_eq_of_lt hxn]
  refine Finset.sum_nbij' f f ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [validTries, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hflip x (hne x (Or.inr hx.2))]
    exact hx.2
  · intro x hx
    simp only [validTries, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hx0 := hne x (Or.inl hx)
    rw [hflip x hx0]
    have hy := repOf_lt hn (c := c) (e := e) x.val
    rw [Nat.sub_sub_self hy.le]
    exact ⟨not_valid_both h.nOdd hy hx, hx⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hff x (hne x (Or.inr hx.2))
  · intro x hx
    simp only [validTries, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hff x (hne x (Or.inl hx))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hflip x (hne x (Or.inr hx.2))]

theorem card_flipTries (hn : 0 < n) (h : RepOk n e c) :
    (Finset.univ.filter fun x : Fin (n - 1 + 1) =>
        validRep n (repOf n e c x.val) = false ∧ validRep n (n - repOf n e c x.val) = true).card =
      (validTries n e c).card := by
  have := sum_flipTries hn h (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] at this
  exact this

theorem failProb_add (hn : 0 < n) (h : RepOk n e c) :
    failProb n e c + 2 * ((validTries n e c).card : ℝ≥0∞) / (n - 1 + 1 : ℕ) = 1 := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n - 1 + 1))))
    (fun x => validRep n (repOf n e c x.val) = true)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n - 1 + 1))).filter
      fun x => ¬ validRep n (repOf n e c x.val) = true)
    (fun x => validRep n (n - repOf n e c x.val) = true)
  simp only [Finset.filter_filter, Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h1 h2
  have hc := card_flipTries hn h
  have hv : validTries n e c = (Finset.univ : Finset (Fin (n - 1 + 1))).filter
      fun x => validRep n (repOf n e c x.val) = true := rfl
  rw [← hv] at h1
  have hnat : (Finset.univ.filter fun x : Fin (n - 1 + 1) =>
      validRep n (repOf n e c x.val) = false ∧ validRep n (n - repOf n e c x.val) = false).card +
        2 * (validTries n e c).card = n - 1 + 1 := by omega
  rw [failProb, ← ENNReal.add_div]
  have : (((Finset.univ.filter fun x : Fin (n - 1 + 1) =>
      validRep n (repOf n e c x.val) = false ∧ validRep n (n - repOf n e c x.val) = false).card :
        ℕ) : ℝ≥0∞) + 2 * ((validTries n e c).card : ℝ≥0∞) = ((n - 1 + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hnat
  rw [this]
  exact ENNReal.div_self (by simp) (by simp)

end RsaPss.Proofs.Euf
