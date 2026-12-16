module

import all RsaPss.Proofs.Euf.Sample
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import all IntegerEncoding

open OracleSpec OracleComp
open scoped ENNReal
open Spec.Modarith

namespace RsaPss.Proofs.Euf

open Reduction

theorem two_pow_bits_le {n : ℕ} (hn : 0 < n) : 2 ^ (bits n - 1) ≤ n := by
  simp only [bits, Nat.pos_iff_ne_zero.1 hn, ite_false, Nat.add_sub_cancel]
  exact (Nat.le_log2 (by omega)).1 le_rfl

theorem two_lt_of_bits {n : ℕ} (hn : 0 < n) (hb : 8 ≤ bits n - 1) : 2 < n := by
  have := two_pow_bits_le hn
  have : 2 ^ 8 ≤ 2 ^ (bits n - 1) := Nat.pow_le_pow_right (by norm_num) hb
  omega

theorem lt_two_pow_bits {n : ℕ} (hn : 0 < n) : n < 2 ^ bits n := by
  simp only [bits, Nat.pos_iff_ne_zero.1 hn, ite_false]
  exact (Nat.log2_lt (by omega)).1 (by omega)

theorem card_filter_mod (m : ℕ) (hm : 8 ≤ m) :
    ((Finset.range (2 ^ m)).filter fun y => y % 256 = 0xbc).card = 2 ^ (m - 8) := by
  have h256 : 2 ^ m = 256 * 2 ^ (m - 8) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]; congr 1; omega
  rw [h256]
  refine (Finset.card_nbij' (fun y => y / 256) (fun j => 256 * j + 0xbc) ?_ ?_ ?_ ?_).trans
    (Finset.card_range _)
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · intro j hj
    simp only [Finset.coe_range, Set.mem_Iio] at hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    omega
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy
    dsimp only
    omega
  · intro j _
    dsimp only
    omega

theorem card_validRep {n : ℕ} (hn : 0 < n) (hb : 8 ≤ bits n - 1) :
    ((Finset.univ : Finset (Fin (n - 1 + 1))).filter fun y => validRep n y.val = true).card =
      2 ^ (bits n - 1 - 8) := by
  rw [← card_filter_mod _ hb]
  have hle := two_pow_bits_le hn
  refine Finset.card_nbij' (fun y => y.val) (fun y => ⟨y % (n - 1 + 1), Nat.mod_lt _ (by omega)⟩)
    ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, validRep,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact hy
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, validRep,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hy
  · intro y _
    ext
    simp only
    exact Nat.mod_eq_of_lt y.isLt
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy
    simp only
    exact Nat.mod_eq_of_lt (by omega)

theorem card_validTries {n e c : ℕ} (hn : 0 < n)
    (hinj : ∀ x < n, ∀ x' < n, repOf n e c x = repOf n e c x' → x = x') :
    (validTries n e c).card =
      ((Finset.univ : Finset (Fin (n - 1 + 1))).filter fun y => validRep n y.val = true).card := by
  classical
  have hlt : ∀ x, repOf n e c x < n - 1 + 1 := fun x => by
    unfold repOf; exact lt_of_lt_of_le (Nat.mod_lt _ hn) (by omega)
  let f : Fin (n - 1 + 1) → Fin (n - 1 + 1) := fun x => ⟨repOf n e c x.val, hlt x.val⟩
  have hfinj : Function.Injective f := fun x x' h => by
    ext; exact hinj x.val (by omega) x'.val (by omega) (congrArg Fin.val h)
  have hfbij : Function.Bijective f := (Finite.injective_iff_bijective).1 hfinj
  unfold validTries
  exact Finset.card_bij (fun x _ => f x) (by simp [f]) (fun x _ x' _ h => hfinj h)
    (fun y hy => by
      obtain ⟨x, rfl⟩ := hfbij.2 y
      exact ⟨x, by simpa [f] using hy, rfl⟩)

theorem failProb_le {n e c : ℕ} (hn : 0 < n) (hb : 8 ≤ bits n - 1) (hok : RepOk n e c) :
    failProb n e c ≤ 255 / 256 := by
  have h1 := failProb_add hn hok
  rw [card_validTries hn hok.inj, card_validRep hn hb] at h1
  have hlt := lt_two_pow_bits hn
  have hk : n - 1 + 1 = n := by omega
  rw [hk] at h1
  have hV : (n : ℝ≥0∞) ≤ 256 * (2 * ((2 ^ (bits n - 1 - 8) : ℕ) : ℝ≥0∞)) := by
    have : n ≤ 256 * (2 * 2 ^ (bits n - 1 - 8)) := by
      have hpow : 2 ^ bits n = 256 * (2 * 2 ^ (bits n - 1 - 8)) := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_succ', ← pow_add]; congr 1; omega
      omega
    exact_mod_cast this
  have hge : (1 / 256 : ℝ≥0∞) ≤ 2 * ((2 ^ (bits n - 1 - 8) : ℕ) : ℝ≥0∞) / (n : ℕ) := by
    rw [ENNReal.le_div_iff_mul_le (by simp only [ne_eq, Nat.cast_eq_zero]; omega) (by simp), one_div, mul_comm,
      ← div_eq_mul_inv, ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm]
    exact hV
  have hsum : (255 / 256 : ℝ≥0∞) + 1 / 256 = 1 := by
    rw [← ENNReal.add_div]; norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hfin : (1 / 256 : ℝ≥0∞) ≠ ⊤ := by norm_num
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  calc failProb n e c + 1 / 256 ≤ failProb n e c + 2 * ((2 ^ (bits n - 1 - 8) : ℕ) : ℝ≥0∞) / (n : ℕ) :=
        add_le_add le_rfl hge
    _ = 255 / 256 + 1 / 256 := by rw [h1, hsum]

theorem repOf_injective {n e d c : ℕ} (hn : 0 < n)
    (hinv : ∀ x < n, Nat.powMod (Nat.powMod x e n) d n = x) (hc : Nat.gcd c n = 1) :
    ∀ x < n, ∀ x' < n, repOf n e c x = repOf n e c x' → x = x' := by
  intro x hx x' hx' h
  unfold repOf at h
  have hm : c * Nat.powMod x e n ≡ c * Nat.powMod x' e n [MOD n] := h
  have hm' := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hc) hm
  have ha : Nat.powMod x e n < n := by rw [Nat.powMod_def]; exact Nat.mod_lt _ hn
  have ha' : Nat.powMod x' e n < n := by rw [Nat.powMod_def]; exact Nat.mod_lt _ hn
  have heq : Nat.powMod x e n = Nat.powMod x' e n := by
    have := hm'; unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
  rw [← hinv x hx, ← hinv x' hx', heq]

theorem repOk_of {n e d c : ℕ} (hn : 2 < n) (hodd : n % 2 = 1)
    (hinv : ∀ x < n, Nat.powMod (Nat.powMod x e n) d n = x) (hc : Nat.gcd c n = 1) :
    RepOk n e c := by
  refine ⟨repOf_injective (by omega) hinv hc, hodd, ?_⟩
  by_contra he
  have heven : Even e := Nat.even_iff.2 (by omega)
  have h := hinv (n - 1) (by omega)
  have hm : (n - 1) ^ e % n = 1 := by
    obtain ⟨k, rfl⟩ := heven
    rw [← two_mul, pow_mul]
    have : (n - 1) ^ 2 % n = 1 := by
      have e1 : (n - 1) ^ 2 = (n - 2) * n + 1 := by
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega]; ring
      rw [e1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.pow_mod, this, one_pow, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.powMod_def (n - 1), hm, Nat.powMod_def, one_pow, Nat.mod_eq_of_lt (by omega)] at h
  omega

end RsaPss.Proofs.Euf
