module

public import Machine.Proofs.Lib.Core
import all IntegerEncoding

@[expose] public section

namespace Machine.Lib

open Spec.Modarith (bits)

theorem bits_le_iff {n k : Nat} : bits n ≤ k ↔ n < 2 ^ k := by
  unfold bits
  split
  · subst_vars; simp
  · rename_i h
    rw [← Nat.log2_lt h]
    omega

theorem size_num (n : Nat) : (Val.num n).size = (bits n + 7) / 8 := rfl

theorem size_num_le_iff {n k : Nat} : (Val.num n).size ≤ k ↔ n < 256 ^ k := by
  rw [size_num, show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul], ← bits_le_iff]
  omega

theorem lt_of_size_le {n k : Nat} (h : (Val.num n).size ≤ k) : n < 256 ^ k := size_num_le_iff.1 h

theorem size_le_of_lt {n k : Nat} (h : n < 256 ^ k) : (Val.num n).size ≤ k := size_num_le_iff.2 h

theorem size_num_mono {a b : Nat} (h : a ≤ b) : (Val.num a).size ≤ (Val.num b).size :=
  size_le_of_lt (lt_of_le_of_lt h (lt_of_size_le le_rfl))

theorem size_toNat_le (v : Val) : (Val.num v.toNat).size ≤ v.size := by
  cases v with
  | num n => exact le_rfl
  | bytes b => simp [Val.toNat, size_num, bits]

theorem size_mul_le (a b : Nat) :
    (Val.num (a * b)).size ≤ (Val.num a).size + (Val.num b).size := by
  apply size_le_of_lt
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (lt_of_size_le le_rfl) (lt_of_size_le le_rfl)

theorem size_add_le (a b : Nat) :
    (Val.num (a + b)).size ≤ max (Val.num a).size (Val.num b).size + 1 := by
  apply size_le_of_lt
  have ha := lt_of_size_le (le_max_left (Val.num a).size (Val.num b).size)
  have hb := lt_of_size_le (le_max_right (Val.num a).size (Val.num b).size)
  rw [Nat.pow_succ]
  omega

theorem size_lt_le {a m : Nat} (h : a < m) : (Val.num a).size ≤ (Val.num m).size :=
  size_num_mono h.le

theorem size_small {a : Nat} (h : a < 256) : (Val.num a).size ≤ 1 := size_le_of_lt (by simpa)

theorem bits_le_size (n : Nat) : bits n ≤ 8 * (Val.num n).size := by
  rw [size_num]; omega

theorem size_le_bits (n : Nat) : (Val.num n).size ≤ bits n := by
  rw [size_num]; omega

theorem bits_mono {a b : Nat} (h : a ≤ b) : bits a ≤ bits b :=
  bits_le_iff.2 (lt_of_le_of_lt h (bits_le_iff.1 le_rfl))

theorem bits_le_self (n : Nat) : bits n ≤ n :=
  bits_le_iff.2 (Nat.lt_two_pow_self)

theorem bits_div_two {n : Nat} (h : n ≠ 0) : bits (n / 2) + 1 = bits n := by
  have key : ∀ k, bits n ≤ k + 1 ↔ bits (n / 2) ≤ k := by
    intro k
    rw [bits_le_iff, bits_le_iff, Nat.pow_succ]
    omega
  have h1 : bits n ≠ 0 := by
    intro h0; have := bits_le_iff.1 (le_of_eq h0); omega
  have a := (key (bits n - 1)).1 (by omega)
  have b := (key (bits (n / 2))).2 le_rfl
  omega

theorem bits_eq_zero {n : Nat} : bits n = 0 ↔ n = 0 := by
  constructor
  · intro h; have := bits_le_iff.1 (le_of_eq h); omega
  · intro h; subst h; simp [bits]

@[simp] theorem size_num_zero : (Val.num 0).size = 0 := by simp [size_num, bits]
@[simp] theorem size_num_one : (Val.num 1).size = 1 := by simp [size_num, bits]
@[simp] theorem size_num_two : (Val.num 2).size = 1 := by simp [size_num, bits]
@[simp] theorem size_num_three : (Val.num 3).size = 1 := by simp [size_num, bits]
@[simp] theorem toNat_num (n : Nat) : (Val.num n).toNat = n := rfl
@[simp] theorem toBytes_bytes (b : List UInt8) : (Val.bytes b).toBytes = b := rfl
@[simp] theorem size_bytes (b : List UInt8) : (Val.bytes b).size = b.length := rfl

theorem size_mod_le (a m : Nat) (hm : 0 < m) : (Val.num (a % m)).size ≤ (Val.num m).size :=
  size_lt_le (Nat.mod_lt _ hm)

theorem size_div_le (a b : Nat) : (Val.num (a / b)).size ≤ (Val.num a).size :=
  size_num_mono (Nat.div_le_self _ _)

theorem size_le_of_le_eight_mul {n k : Nat} (h : n ≤ 8 * k) : (Val.num n).size ≤ k + 1 := by
  apply size_le_of_lt
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k ≤ 256 ^ k := Nat.pow_le_pow_left (by omega) k
  rw [Nat.pow_succ]
  omega

theorem bits_lt_of_two_mul_lt {x y : Nat} (h : 2 * x < y) : bits x + 1 ≤ bits y := by
  by_cases hx : x = 0
  · subst hx
    have : bits y ≠ 0 := fun h0 => by have := bits_eq_zero.1 h0; omega
    simp [bits_eq_zero.2 rfl]; omega
  · have hb : bits x ≠ 0 := fun h0 => hx (bits_eq_zero.1 h0)
    have h1 : 2 ^ (bits x - 1) ≤ x := by
      have := mt (bits_le_iff (n := x) (k := bits x - 1)).2 (by omega)
      omega
    have h2 : 2 ^ bits x ≤ y := by
      have : 2 ^ bits x = 2 * 2 ^ (bits x - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      omega
    have := mt (bits_le_iff (n := y) (k := bits x)).1 (by omega)
    omega

theorem two_mul_mod_lt {a b : Nat} (hb : 0 < b) (h : b ≤ a) : 2 * (a % b) < a := by
  have h1 := Nat.mod_lt a hb
  have h2 : a % b + b ≤ a := by
    have := Nat.mod_add_div a b
    have : 1 ≤ a / b := (Nat.one_le_div_iff hb).2 h
    nlinarith
  omega

theorem size_le_max {n a b : Nat} (h : n ≤ max a b) :
    (Val.num n).size ≤ (Val.num a).size + (Val.num b).size := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab] at h; have := size_num_mono h; omega
  · rw [max_eq_left hab] at h; have := size_num_mono h; omega

end Machine.Lib
