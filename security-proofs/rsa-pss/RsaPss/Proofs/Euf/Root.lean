module

import all RsaPss.Proofs.Reduction
import Machine.Proofs.Lib.ModInv
import all RsaPss.Proofs.Key
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace RsaPss.Proofs.Euf

open Reduction

theorem modInv_spec {x m : ℕ} (hm : 0 < m) (h : Nat.gcd x m = 1) :
    (x : ZMod m) * (modInv x m : ZMod m) = 1 := by
  have hg := Nat.gcd_eq_gcd_ab x m
  rw [h] at hg
  have hcast : ((modInv x m : ℕ) : ZMod m) = ((Nat.gcdA x m : ℤ) : ZMod m) := by
    have hnn : 0 ≤ Nat.gcdA x m % (m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
    have hk : ((modInv x m : ℕ) : ℤ) = Nat.gcdA x m % (m : ℤ) := by
      unfold modInv; rw [Machine.Lib.euclidInv_eq_gcdA hm h]; exact Int.toNat_of_nonneg hnn
    calc ((modInv x m : ℕ) : ZMod m) = (((modInv x m : ℕ) : ℤ) : ZMod m) :=
          (Int.cast_natCast _).symm
      _ = _ := by rw [hk, ZMod.intCast_mod]
  have h1 := congrArg (fun z : ℤ => (z : ZMod m)) hg
  simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero] at h1
  rw [hcast, ← h1]

theorem natCast_powMod (a e n : ℕ) : ((Nat.powMod a e n : ℕ) : ZMod n) = (a : ZMod n) ^ e := by
  rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]

theorem eq_of_zmod_eq {a b n : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

theorem mod_one_of_zmod {a m : ℕ} (hm : 1 < m) (h : (a : ZMod m) = 1) : a % m = 1 := by
  have : (a : ZMod m) = ((1 : ℕ) : ZMod m) := by rw [h, Nat.cast_one]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm] at this
  exact this

theorem invertByFactor_spec {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) {x : ℕ} (hx : x < p * q) :
    invertByFactor (p * q) e p (Nat.powMod x e (p * q)) = x := by
  have hpos : 0 < Nat.lcm (p - 1) (q - 1) :=
    Nat.lcm_pos (by have := hp.two_le; omega) (by have := hq.two_le; omega)
  have hl : 1 < Nat.lcm (p - 1) (q - 1) := by
    by_contra h
    have h1 : Nat.lcm (p - 1) (q - 1) = 1 := by omega
    rw [h1, Nat.mod_one] at hed; exact absurd hed (by norm_num)
  have hcop : Nat.gcd e (Nat.lcm (p - 1) (q - 1)) = 1 := by
    have h1 : Nat.gcd e (Nat.lcm (p - 1) (q - 1)) ∣ e * d :=
      Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _
    have h2 : Nat.gcd e (Nat.lcm (p - 1) (q - 1)) ∣ Nat.lcm (p - 1) (q - 1) := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd e (Nat.lcm (p - 1) (q - 1)) ∣ e * d % Nat.lcm (p - 1) (q - 1) :=
      (Nat.dvd_mod_iff h2).2 h1
    rw [hed] at h3
    exact Nat.dvd_one.1 h3
  have hed' : e * modInv e (Nat.lcm (p - 1) (q - 1)) % Nat.lcm (p - 1) (q - 1) = 1 := by
    apply mod_one_of_zmod hl
    rw [Nat.cast_mul]; exact modInv_spec hpos hcop
  unfold invertByFactor
  simp only [Nat.mul_div_cancel_left _ hp.pos]
  exact powMod_powMod_of_rsa hp hq hpq hed' hx

theorem invertByFactor_gcd {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) {x₀ c : ℕ} (hx₀ : x₀ < p * q) (hc0 : c ≠ 0)
    (hc : c < p * q) (hg : Nat.gcd c (p * q) ≠ 1) :
    invertByFactor (p * q) e (Nat.gcd c (p * q)) (Nat.powMod x₀ e (p * q)) = x₀ := by
  have hgd : Nat.gcd c (p * q) ∣ p * q := Nat.gcd_dvd_right _ _
  have hglt : Nat.gcd c (p * q) < p * q :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) (Nat.gcd_dvd_left _ _)) hc
  obtain ⟨g₁, g₂, hg₁, hg₂, hgg⟩ := Nat.dvd_mul.1 hgd
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp _ hg₁) with h1 | h1 <;>
    rcases (Nat.Prime.eq_one_or_self_of_dvd hq _ hg₂) with h2 | h2
  · exact absurd (by rw [← hgg, h1, h2]) hg
  · rw [h1, h2, one_mul] at hgg
    rw [← hgg]
    have hed' : e * d % Nat.lcm (q - 1) (p - 1) = 1 := by rwa [Nat.lcm_comm]
    have := invertByFactor_spec hq hp hpq.symm hed' (x := x₀) (by rw [Nat.mul_comm]; exact hx₀)
    rw [Nat.mul_comm q p] at this
    exact this
  · rw [h1, h2, mul_one] at hgg
    rw [← hgg]
    exact invertByFactor_spec hp hq hpq hed hx₀
  · rw [h1, h2] at hgg; omega

theorem extract_arith {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) {x₀ yStar x s y : ℕ} (hx₀ : x₀ < p * q)
    (hyStar : Nat.powMod x₀ e (p * q) = yStar) (hx : x < p * q)
    (hy : y = yStar * Nat.powMod x e (p * q) % (p * q)) (hy0 : y ≠ 0) (hs : s < p * q)
    (hsy : Nat.powMod s e (p * q) = y) :
    (if Nat.gcd x (p * q) = 1 then s * modInv x (p * q) % (p * q)
      else invertByFactor (p * q) e (Nat.gcd x (p * q)) yStar) = x₀ := by
  set n := p * q with hn
  have hn0 : 0 < n := Nat.mul_pos hp.pos hq.pos
  split
  · rename_i hg
    set r := s * modInv x n % n
    have hr : r < n := Nat.mod_lt _ hn0
    have hre : Nat.powMod r e n = Nat.powMod x₀ e n := by
      refine eq_of_zmod_eq (by rw [Nat.powMod_def]; exact Nat.mod_lt _ hn0)
        (by rw [Nat.powMod_def]; exact Nat.mod_lt _ hn0) ?_
      rw [natCast_powMod, natCast_powMod]
      have hr' : (r : ZMod n) = (s : ZMod n) * (modInv x n : ZMod n) := by
        simp only [r, ZMod.natCast_mod, Nat.cast_mul]
      have hs' : (s : ZMod n) ^ e = (yStar : ZMod n) * (x : ZMod n) ^ e := by
        have := congrArg (Nat.cast : ℕ → ZMod n) hsy
        rw [natCast_powMod, hy, ZMod.natCast_mod, Nat.cast_mul, natCast_powMod] at this
        exact this
      have hys : (x₀ : ZMod n) ^ e = yStar := by rw [← natCast_powMod, hyStar]
      have hinv := modInv_spec hn0 hg
      rw [hr', mul_pow, hs', hys, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
    calc r = Nat.powMod (Nat.powMod r e n) d n := (powMod_powMod_of_rsa hp hq hpq hed hr).symm
      _ = _ := by rw [hre]; exact powMod_powMod_of_rsa hp hq hpq hed hx₀
  · rename_i hg
    have he : e ≠ 0 := by rintro rfl; simp at hed
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hy0
      rw [hy, Nat.powMod_def, zero_pow he, Nat.zero_mod, mul_zero, Nat.zero_mod]
    have hgd : Nat.gcd x n ∣ n := Nat.gcd_dvd_right _ _
    have hglt : Nat.gcd x n < n :=
      lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) (Nat.gcd_dvd_left _ _)) hx
    obtain ⟨g₁, g₂, hg₁, hg₂, hgg⟩ := Nat.dvd_mul.1 hgd
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp _ hg₁) with h1 | h1 <;>
      rcases (Nat.Prime.eq_one_or_self_of_dvd hq _ hg₂) with h2 | h2
    · exact absurd (by rw [← hgg, h1, h2]) hg
    · rw [h1, h2, one_mul] at hgg
      rw [← hgg, ← hyStar]
      have hed' : e * d % Nat.lcm (q - 1) (p - 1) = 1 := by rwa [Nat.lcm_comm]
      have := invertByFactor_spec hq hp hpq.symm hed' (x := x₀) (by rw [Nat.mul_comm]; exact hx₀)
      rw [Nat.mul_comm q p] at this
      exact this
    · rw [h1, h2, mul_one] at hgg
      rw [← hgg, ← hyStar]
      exact invertByFactor_spec hp hq hpq hed hx₀
    · rw [h1, h2, ← hn] at hgg; omega

end RsaPss.Proofs.Euf
