module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Cost
import RsaPss.Proofs.Machine.Tactic
import all RsaPss.Proofs.Machine.Inv
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import IntegerEncodingTheorems
import all IntegerEncoding
import all RsaVerify
import all CeilDiv

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

structure WInv (L n e y : Nat) (v : View) : Prop where
  pos : 0 < n
  lt : e < n
  consts : Consts L n e y v.1
  tab0 : ∀ p ∈ v.2 0, p.2.length ≤ L + 1 + 2 * modulusLength n
  tab1 : ∀ p ∈ v.2 1, p.2.length ≤ modulusLength n

def bsize : Val → Nat
  | .num x => bits x
  | .bytes b => 8 * b.length

theorem size_le_of_bsize {x : Val} {W : Nat} (h : bsize x ≤ 8 * W) : x.size ≤ W := by
  cases x with
  | num m => simp only [bsize] at h; simp only [Val.size, Spec.ceilDiv]; omega
  | bytes b => simp only [bsize] at h; simp only [Val.size]; omega

theorem bits_le_self (x : Nat) : bits x ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [bits]
  · have := (bits_le_iff x x).2 Nat.lt_two_pow_self; exact this

theorem bits_mono {a b : Nat} (h : a ≤ b) : bits a ≤ bits b :=
  (bits_le_iff a (bits b)).2 (lt_of_le_of_lt h ((bits_le_iff b (bits b)).1 le_rfl))

theorem bits_lt {a n : Nat} (h : a < n) : bits a ≤ bits n := bits_mono h.le

theorem bits_mul_le (a b : Nat) : bits (a * b) ≤ bits a + bits b := by
  rw [bits_le_iff, pow_add]
  have ha := (bits_le_iff a (bits a)).1 le_rfl
  have hb := (bits_le_iff b (bits b)).1 le_rfl
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · simp
  · exact Nat.mul_lt_mul_of_lt_of_le ha hb.le (by positivity)

theorem bits_add_le (a b : Nat) : bits (a + b) ≤ max (bits a) (bits b) + 1 := by
  rw [bits_le_iff, pow_succ]
  have ha := (bits_le_iff a (bits a)).1 le_rfl
  have hb := (bits_le_iff b (bits b)).1 le_rfl
  have h1 : 2 ^ bits a ≤ 2 ^ max (bits a) (bits b) := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ bits b ≤ 2 ^ max (bits a) (bits b) := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega

theorem bits_os2ip_le (b : List UInt8) : bits (os2ip b) ≤ 8 * b.length := by
  rw [bits_le_iff, pow_mul]
  exact lt_of_lt_of_le (Spec.Endian.beValue_lt b) (by norm_num)

theorem length_i2osp_le (x k : Nat) : ((i2osp x k).getD []).length ≤ k := by
  cases h : i2osp x k with
  | none => simp
  | some c => simp [length_i2osp h]

theorem bits_ite_le (p : Prop) [Decidable p] : bits (if p then 1 else 0) ≤ 1 := by
  split <;> simp [bits]

theorem bits_powMod_le {a b m : Nat} (hm : 0 < m) : bits (Nat.powMod a b m) ≤ bits m :=
  bits_lt (by rw [Nat.powMod_def]; exact Nat.mod_lt _ hm)

theorem bits_powMod_le' {a b m : Nat} (hm : 0 < m) :
    bits (if m = 0 then 0 else Nat.powMod a b m) ≤ bits m := by
  rw [if_neg hm.ne']; exact bits_powMod_le hm

theorem bits_mod_le_right {a m : Nat} (hm : 0 < m) : bits (a % m) ≤ bits m :=
  bits_lt (Nat.mod_lt _ hm)

theorem bits_mod_le (a m : Nat) : bits (a % m) ≤ bits a := bits_mono (Nat.mod_le _ _)

theorem bits_sub_le (a b : Nat) : bits (a - b) ≤ bits a := bits_mono (Nat.sub_le _ _)

theorem bits_div_le (a b : Nat) : bits (a / b) ≤ bits a := bits_mono (Nat.div_le_self _ _)

theorem bits_gcd_le {a m : Nat} (hm : 0 < m) : bits (Nat.gcd a m) ≤ bits m :=
  bits_mono (Nat.gcd_le_right _ hm)

theorem bits_gcd_le' (a b : Nat) : bits (Nat.gcd a b) ≤ max (bits a) (bits b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · exact le_trans (bits_gcd_le hb) (le_max_right _ _)

theorem bits_modInv_le (a m : Nat) :
    bits (Machine.Lib.euclidInv a m) ≤ max (bits m) 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Machine.Lib.euclidInv, Machine.Lib.invLoop, bits]
  · exact le_trans (bits_mono (Machine.Lib.euclidInv_lt hm).le) (le_max_left _ _)

theorem size_findVal_le {t : List (List UInt8 × List UInt8)} {B : Nat}
    (h : ∀ p ∈ t, p.2.length ≤ B) (k : List UInt8) : bsize (findVal t k) ≤ 8 * B := by
  unfold findVal
  cases hf : t.find? (·.1 = k) with
  | none => simp [bsize, bits]
  | some p => have := h p (List.mem_of_find?_eq_some hf); simp [bsize]; omega


theorem size_toNat_le (x : Val) : bits x.toNat ≤ bsize x := by
  cases x with
  | num m => exact le_rfl
  | bytes b => simp [Val.toNat, bsize, bits]

theorem length_toBytes_le (x : Val) : 8 * x.toBytes.length ≤ bsize x := by
  cases x <;> simp [Val.toBytes, bsize]

variable {L n e y : Nat}

theorem WInv.upd {v : View} (h : WInv L n e y v) {d : Nat} (hd : d ∉ constRegs) (x : Val) :
    WInv L n e y (upd v d x) := ⟨h.pos, h.lt, (consts_update hd x).2 h.consts, h.tab0, h.tab1⟩

theorem WInv.ins0 {v : View} (h : WInv L n e y v) {k x : List UInt8}
    (hx : x.length ≤ L + 1 + 2 * modulusLength n) : WInv L n e y (ins v 0 k x) where
  pos := h.pos
  lt := h.lt
  consts := h.consts
  tab0 := by
    intro p hp
    simp only [ins, Function.update_self, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact h.tab0 p hp
    · exact hx
  tab1 := by simpa [ins] using h.tab1

theorem WInv.ins1 {v : View} (h : WInv L n e y v) {k x : List UInt8}
    (hx : x.length ≤ modulusLength n) : WInv L n e y (ins v 1 k x) where
  pos := h.pos
  lt := h.lt
  consts := h.consts
  tab0 := by simpa [ins] using h.tab0
  tab1 := by
    intro p hp
    simp only [ins, Function.update_self, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact h.tab1 p hp
    · exact hx

theorem size_eq_bsize (x : Val) : x.size = (bsize x + 7) / 8 := by
  cases x with
  | num m => simp only [Val.size, bsize, Spec.ceilDiv]; omega
  | bytes b => simp only [Val.size, bsize]; omega

theorem mgfBlocks_le (L n : Nat) : mgfBlocks L n ≤ maskLen L n := by
  unfold mgfBlocks Spec.ceilDiv
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have : (maskLen L n + L - 1) / L < maskLen L n + 1 := by
      rw [Nat.div_lt_iff_lt_mul hL]
      have : maskLen L n ≤ maskLen L n * L := Nat.le_mul_of_pos_right _ hL
      rw [Nat.add_mul]; omega
    omega

theorem mgfBlocks_mul_le (L n : Nat) : mgfBlocks L n * L ≤ maskLen L n + L := by
  unfold mgfBlocks Spec.ceilDiv
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have := Nat.div_mul_le_self (maskLen L n + L - 1) L
    omega

theorem one_le_bits {n : Nat} (hn : 0 < n) : 1 ≤ bits n := by
  have := (bits_le_iff n 0).not.2 (by simp; omega)
  omega

end RsaPss.Proofs.Mach
