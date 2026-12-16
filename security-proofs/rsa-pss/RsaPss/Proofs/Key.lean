module

public import RsaPss.Assumption
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic

open OracleComp

namespace RsaPss.Proofs

noncomputable def rsaAdvantageAt (key : RsaKey) (inv : Inverter) : ENNReal :=
  𝒟[do
    let x ← $[0..key.n - 1]
    let candidate ← inv key.publicKey (Nat.powMod x.val key.e key.n)
    return decide (candidate = x.val)] {true}

theorem pow_modEq_self_of_dvd {p : Nat} (hp : p.Prime) {m : Nat} (hm : 1 ≤ m)
    (hdvd : p - 1 ∣ m - 1) (x : Nat) : x ^ m ≡ x [MOD p] := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  obtain ⟨j, hj⟩ := hdvd
  have hm' : m = 1 + (p - 1) * j := by omega
  generalize (x : ZMod p) = a
  by_cases ha : a = 0
  · subst ha; exact zero_pow (by omega)
  · rw [hm', pow_add, pow_one, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, mul_one]

theorem powMod_powMod_of_rsa {p q e d : Nat} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) {x : Nat} (hx : x < p * q) :
    Nat.powMod (Nat.powMod x e (p * q)) d (p * q) = x := by
  rw [Nat.powMod_def, Nat.powMod_def, ← Nat.pow_mod, ← Nat.pow_mul]
  have hm : 1 ≤ e * d := by
    rcases Nat.eq_zero_or_pos (e * d) with h | h
    · rw [h, Nat.zero_mod] at hed; exact absurd hed (by decide)
    · exact h
  have hl : Nat.lcm (p - 1) (q - 1) ∣ e * d - 1 := by
    have := Nat.div_add_mod (e * d) (Nat.lcm (p - 1) (q - 1))
    rw [hed] at this
    exact ⟨e * d / Nat.lcm (p - 1) (q - 1), by omega⟩
  have h1 := pow_modEq_self_of_dvd hp hm ((Nat.dvd_lcm_left _ _).trans hl) x
  have h2 := pow_modEq_self_of_dvd hq hm ((Nat.dvd_lcm_right _ _).trans hl) x
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨h1, h2⟩
  rw [h, Nat.mod_eq_of_lt hx]

theorem modulus_pos (key : RsaKey) : 0 < key.n :=
  Nat.mul_pos key.primeP.1.pos key.primeQ.1.pos

theorem privateExponent_spec (key : RsaKey) :
    key.e * key.d % Nat.lcm (key.p - 1) (key.q - 1) = 1 := by
  let m := Nat.lcm (key.p - 1) (key.q - 1)
  have hm : 1 < m := by
    have hp := key.primeP.1.two_le
    have hq := key.primeQ.1.two_le
    have ho := Nat.odd_iff.mp key.primeP.2
    have hle : key.p - 1 ≤ m := Nat.le_lcm_left _ (by omega)
    omega
  have hinv : ((key.e * key.d : Nat) : ZMod m) = (1 : Nat) := by
    rw [Nat.cast_mul, Nat.cast_one]
    exact ZMod.mul_val_inv key.coprime
  exact ((ZMod.natCast_eq_natCast_iff' _ _ m).1 hinv).trans (Nat.mod_eq_of_lt hm)

theorem rsa_inverse (key : RsaKey) (x : Nat) (hx : x < key.n) :
    Nat.powMod (Nat.powMod x key.e key.n) key.d key.n = x :=
  powMod_powMod_of_rsa key.primeP.1 key.primeQ.1 key.distinct (privateExponent_spec key) hx

end RsaPss.Proofs
