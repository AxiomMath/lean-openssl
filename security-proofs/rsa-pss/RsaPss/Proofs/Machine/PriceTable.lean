module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Cost
import RsaPss.Proofs.Machine.Tactic
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Machine.PriceSize
import all RsaPss.Proofs.Machine.PriceBase
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import IntegerEncodingTheorems
import all IntegerEncoding
import all RsaVerify
import all CeilDiv

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

def cw (L n tr : Nat) : Nat := Spec.ceilDiv (bits n) 8 + L + Spec.ceilDiv (bits tr) 8 + 8

variable {J : View → Prop} {B : Nat → Nat} {T : List Nat}

abbrev OB (J : View → Prop) (B : Nat → Nat) (T : List Nat) (o : Op) (args : List Nat) (b : Nat) :
    Prop :=
  ∀ v : View, J v → BndX B T v → bsize (Op.eval o (List.map v.1 args)) ≤ b

section ob
variable {b : Nat}


theorem ob_add {a c : Nat} (ha : a ∉ T) (hc : c ∉ T) (h : max (B a) (B c) + 1 ≤ b) : OB J B T .add [a, c] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_add_le _ _).trans (le_trans (by have := hb.bits ha; have := hb.bits hc; omega) h)

theorem ob_sub {a c : Nat} (ha : a ∉ T) (h : B a ≤ b) : OB J B T .sub [a, c] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_sub_le _ _).trans ((hb.bits ha).trans h)

theorem ob_div {a c : Nat} (ha : a ∉ T) (h : B a ≤ b) : OB J B T .div [a, c] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_div_le _ _).trans ((hb.bits ha).trans h)

theorem ob_mod {a c : Nat} (ha : a ∉ T) (h : B a ≤ b) : OB J B T .mod [a, c] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_mod_le _ _).trans ((hb.bits ha).trans h)

theorem ob_mul {a c : Nat} (ha : a ∉ T) (hc : c ∉ T) (h : B a + B c ≤ b) : OB J B T .mul [a, c] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_mul_le _ _).trans (le_trans (by have := hb.bits ha; have := hb.bits hc; omega) h)

theorem bits_le_one {x : Nat} (h : bits x ≤ 1) : x ≤ 1 := by
  have := (bits_le_iff x 1).1 h; omega

theorem ob_mul_flag {a c : Nat} (ha : a ∉ T) (hc : c ∉ T) (ha1 : B a ≤ 1) (h : B c ≤ b) : OB J B T .mul [a, c] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  have h1 := bits_le_one ((hb.bits ha).trans ha1)
  refine le_trans (bits_mono ?_) ((hb.bits hc).trans h)
  rcases Nat.lt_or_ge (v.1 a).toNat 1 with h0 | h0
  · have : (v.1 a).toNat = 0 := by omega
    simp [this]
  · have : (v.1 a).toNat = 1 := by omega
    simp [this]

theorem ob_gcd {a c : Nat} (ha : a ∉ T) (hc : c ∉ T) (h : max (B a) (B c) ≤ b) : OB J B T .gcd [a, c] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_gcd_le' _ _).trans (le_trans (by have := hb.bits ha; have := hb.bits hc; omega) h)

theorem ob_modInv {a c : Nat} (hc : c ∉ T) (h : max (B c) 1 ≤ b) : OB J B T .modInv [a, c] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_modInv_le _ _).trans (le_trans (by have := hb.bits hc; omega) h)

theorem ob_lt {a c : Nat} (h : 1 ≤ b) : OB J B T .lt [a, c] b := fun v _ _ => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_ite_le _).trans h

theorem ob_eq {a c : Nat} (h : 1 ≤ b) : OB J B T .eq [a, c] b := fun v _ _ => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_ite_le _).trans h

theorem ob_bits {a : Nat} (ha : a ∉ T) (h : B a ≤ b) : OB J B T .bits [a] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_le_self _).trans ((hb.bits ha).trans h)

theorem ob_length {a : Nat} (ha : a ∉ T) (h : B a ≤ b) : OB J B T .length [a] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_le_self _).trans (by have := hb.len ha; omega)

theorem ob_append {a c : Nat} (ha : a ∉ T) (hc : c ∉ T) (h : B a + B c ≤ b) : OB J B T .append [a, c] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize, List.length_append]
  have := hb.len ha; have := hb.len hc; omega

theorem ob_take {k a : Nat} (ha : a ∉ T) (h : B a ≤ b) : OB J B T .take [k, a] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize, List.length_take]
  have := hb.len ha; omega

theorem ob_take_c {k a : Nat} (h : ∀ v, J v → 8 * (v.1 k).toNat ≤ b) : OB J B T .take [k, a] b :=
  fun v hv _ => by
    simp only [List.map, Op.eval, bsize, List.length_take]
    have := h v hv; omega

theorem ob_drop {k a : Nat} (ha : a ∉ T) (h : B a ≤ b) : OB J B T .drop [k, a] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize, List.length_drop]
  have := hb.len ha; omega

theorem ob_xor {a c : Nat} (hc : c ∉ T) (h : B c ≤ b) : OB J B T .xor [a, c] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize, List.length_zipWith]
  have := hb.len hc; omega

theorem ob_xor_l {a c : Nat} (ha : a ∉ T) (h : B a ≤ b) : OB J B T .xor [a, c] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize, List.length_zipWith]
  have := hb.len ha; omega

theorem ob_clearTop {k a : Nat} (ha : a ∉ T) (h : B a ≤ b) : OB J B T .clearTop [k, a] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  have := hb.len ha
  split <;> simp_all <;> omega

theorem ob_i2osp_c {x k : Nat} (h : ∀ v, J v → 8 * (v.1 k).toNat ≤ b) : OB J B T .i2osp [x, k] b :=
  fun v hv _ => by
    simp only [List.map, Op.eval, bsize]
    have := length_i2osp_le (v.1 x).toNat (v.1 k).toNat
    have := h v hv; omega

theorem ob_os2ip {a : Nat} (ha : a ∉ T) (h : B a ≤ b) : OB J B T .os2ip [a] b := fun v _ hb => by
  simp only [List.map, Op.eval, bsize]
  exact (bits_os2ip_le _).trans (by have := hb.len ha; omega)

end ob

variable {L n e y : Nat}

theorem ob_mod_n {a b : Nat} (hJ : ∀ v, J v → WInv L n e y v) (h : Spec.Modarith.bits n ≤ b) :
    ∀ v : View, J v → BndX B T v → bsize (Op.eval .mod (List.map v.1 [a, rN])) ≤ b :=
  fun v hv' _ => by
    have hv := hJ v hv'
    simp only [List.map, Op.eval, bsize, hv.consts.hn, toNat_num]
    exact (bits_mod_le_right hv.pos).trans h

theorem ob_powMod_n {a c b : Nat} (hJ : ∀ v, J v → WInv L n e y v)
    (h : Spec.Modarith.bits n ≤ b) :
    ∀ v : View, J v → BndX B T v →
      bsize (Op.eval .powMod (List.map v.1 [a, c, rN])) ≤ b :=
  fun v hv' _ => by
    have hv := hJ v hv'
    simp only [List.map, Op.eval, bsize, hv.consts.hn, toNat_num]
    exact (bits_powMod_le' hv.pos).trans h

theorem ob_lookup0 {d k : Nat} (hJ : ∀ v, J v → WInv L n e y v)
    (h : 8 * (L + 1 + 2 * modulusLength n) ≤ B d) :
    ∀ v, J v → BndX B T v → bsize (lookVal v 0 k) ≤ B d :=
  fun _ hv _ => (size_findVal_le (hJ _ hv).tab0 _).trans h

theorem ob_lookup1 {d k : Nat} (hJ : ∀ v, J v → WInv L n e y v) (h : 8 * modulusLength n ≤ B d) :
    ∀ v, J v → BndX B T v → bsize (lookVal v 1 k) ≤ B d :=
  fun _ hv _ => (size_findVal_le (hJ _ hv).tab1 _).trans h

theorem ob_sample_n {d : Nat} (hJ : ∀ v, J v → WInv L n e y v) (h : Spec.Modarith.bits n ≤ B d) :
    ∀ v, J v → BndX B T v → ∀ x, x ≤ (v.1 rN).toNat - 1 → Spec.Modarith.bits x ≤ B d :=
  fun _ hv' _ x hx => by
    have hv := hJ _ hv'
    rw [hv.consts.hn, toNat_num] at hx
    exact (bits_mono (by have := hv.pos; omega)).trans h

theorem ins0_inv {k x : Nat} (hx : x ∉ T) (h : B x ≤ 8 * (L + 1 + 2 * modulusLength n)) :
    ∀ v, WInv L n e y v → BndX B T v → WInv L n e y (ins v 0 (v.1 k).toBytes (v.1 x).toBytes) :=
  fun _ hv hb => hv.ins0 (by have := hb.len hx; omega)

theorem ins1_inv {k x : Nat} (hx : x ∉ T) (h : B x ≤ 8 * modulusLength n) :
    ∀ v, WInv L n e y v → BndX B T v → WInv L n e y (ins v 1 (v.1 k).toBytes (v.1 x).toBytes) :=
  fun _ hv hb => hv.ins1 (by have := hb.len hx; omega)

theorem size_num_le (x : Nat) : (Val.num x).size ≤ x := by
  have := bits_le_self x
  simp only [Val.size, Spec.ceilDiv]; omega

theorem prod_le2 {a b W : Nat} (ha : a + 1 ≤ 2 * W) (hb : b + 1 ≤ 2 * W) :
    (a + 1) * (b + 1) ≤ 4 * (W * W) := by
  have := Nat.mul_le_mul ha hb
  have e : 2 * W * (2 * W) = 4 * (W * W) := by ring
  omega

theorem prod_leS {a b W S : Nat} (ha : a + 1 ≤ S + W) (hb : b + 1 ≤ W) :
    (a + 1) * (b + 1) ≤ W * S + W * W := by
  have := Nat.mul_le_mul ha hb
  have e : (S + W) * W = W * S + W * W := by ring
  omega

theorem pow_core {a b bb m W : Nat} (hb : b + 1 ≤ 2 * W) (hbb : bb ≤ 16 * W) (hm : m + 1 ≤ W) :
    bb * (6 * (m + 1) ^ 2 + 4 * b + 6) ≤ 96 * (W * W * W) + 128 * (W * W) + 96 * W := by
  have e2 := Nat.pow_le_pow_left hm 2
  have e3 : 6 * (m + 1) ^ 2 + 4 * b + 6 ≤ 6 * (W * W) + 8 * W + 6 := by
    rw [show W * W = W ^ 2 by ring]; omega
  have e4 := Nat.mul_le_mul hbb e3
  have e5 : 16 * W * (6 * (W * W) + 8 * W + 6) = 96 * (W * W * W) + 128 * (W * W) + 96 * W := by
    ring
  omega

theorem pow_le2 {a b bb m W : Nat} (ha : a + 1 ≤ 2 * W) (hb : b + 1 ≤ 2 * W) (hbb : bb ≤ 16 * W)
    (hm : m + 1 ≤ W) (hW : 9 ≤ W) :
    Machine.Lib.powModBitsCost a b bb m + m + 4 ≤ 200 * (W * W * W) := by
  simp only [Machine.Lib.powModBitsCost]
  have e1 := Nat.mul_le_mul ha hm
  have e4 := pow_core (a := a) hb hbb hm
  have e7 : 2 * W * W = 2 * (W * W) := by ring
  have e8 : 9 * (W * W) ≤ W * W * W := Nat.mul_le_mul_right _ hW |>.trans_eq (by ring)
  have e9 : 9 * W ≤ W * W := Nat.mul_le_mul_right _ hW
  omega

theorem pow_leS {a b bb m W S : Nat} (ha : a + 1 ≤ S + W) (hb : b + 1 ≤ 2 * W) (hbb : bb ≤ 16 * W)
    (hm : m + 1 ≤ W) (hW : 9 ≤ W) :
    Machine.Lib.powModBitsCost a b bb m + m + 4 ≤ W * S + 200 * (W * W * W) := by
  simp only [Machine.Lib.powModBitsCost]
  have e1 := Nat.mul_le_mul ha hm
  have e4 := pow_core (a := a) hb hbb hm
  have e7 : (S + W) * W = W * S + W * W := by ring
  have e8 : 9 * (W * W) ≤ W * W * W := Nat.mul_le_mul_right _ hW |>.trans_eq (by ring)
  have e9 : 9 * W ≤ W * W := Nat.mul_le_mul_right _ hW
  omega

theorem bits_le2 {a W : Nat} (ha : a + 1 ≤ 2 * W) : Machine.Lib.bitsCost a ≤ 320 * (W * W) := by
  simp only [Machine.Lib.bitsCost]
  have := Nat.mul_le_mul ha ha
  have e : 2 * W * (2 * W) = 4 * (W * W) := by ring
  have e' : (a + 1) ^ 2 = (a + 1) * (a + 1) := by ring
  omega

theorem gcd_le2 {a b W : Nat} (ha : a + 1 ≤ W) (hb : b + 1 ≤ W) :
    Machine.Lib.gcdCost a b ≤ 512 * (W * W * W) := by
  simp only [Machine.Lib.gcdCost]
  have h : a + b + 1 ≤ 2 * W := by omega
  have := Nat.pow_le_pow_left h 3
  have e : (2 * W) ^ 3 = 8 * (W * W * W) := by ring
  omega

theorem modInv_le2 {a m W : Nat} (ha : a + 1 ≤ 2 * W) (hm : m + 1 ≤ 2 * W) (hW : 9 ≤ W) :
    Machine.Lib.modInvCost a m + m + 4 ≤ 4096 * (W * W * W) := by
  simp only [Machine.Lib.modInvCost]
  have e1 := Nat.mul_le_mul ha hm
  have e2 := Nat.pow_le_pow_left hm 3
  have e3 : (2 * W) ^ 3 = 8 * (W * W * W) := by ring
  have e4 : 2 * W * (2 * W) = 4 * (W * W) := by ring
  have e8 : 9 * (W * W) ≤ W * W * W := Nat.mul_le_mul_right _ hW |>.trans_eq (by ring)
  have e9 : 9 * W ≤ W * W := Nat.mul_le_mul_right _ hW
  omega

theorem modInv_le1 {a m W : Nat} (ha : a + 1 ≤ 2 * W) (hm : m + 1 ≤ W) (hW : 9 ≤ W) :
    Machine.Lib.modInvCost a m + m + 4 ≤ 410 * (W * W * W) := by
  simp only [Machine.Lib.modInvCost]
  have e1 := Nat.mul_le_mul ha hm
  have e2 := Nat.pow_le_pow_left hm 3
  have e3 : W ^ 3 = W * W * W := by ring
  have e4 : 2 * W * W = 2 * (W * W) := by ring
  have e8 : 9 * (W * W) ≤ W * W * W := Nat.mul_le_mul_right _ hW |>.trans_eq (by ring)
  have e9 : 9 * W ≤ W * W := Nat.mul_le_mul_right _ hW
  omega

theorem clearTop_le {k a W : Nat} (h : k + a ≤ 2 * W) (hW : 9 ≤ W) : clearTopCost k a ≤ 256 * W := by
  simp only [clearTopCost]; omega

def Bw0 (L n tr : Nat) (r : Nat) : Nat :=
  if r = 0 then bits n else
  if r = 1 then bits n else
  if r = 2 then bits n else
  if r = 4 then 8 * (L + modulusLength n) else
  if r = 5 then bits n + 1 else
  if r = 7 then bits tr else
  if r = 10 then 0 else
  if r = 11 then 1 else
  if r = 12 then L else
  if r = 13 then bits n + 4 else
  if r = 14 then bits n + 4 else
  if r = 15 then bits n + 4 else
  if r = 16 then L + bits n + 5 else
  if r = 17 then 2 * L + bits n + 5 else
  if r = 19 then bits n + 8 else
  if r = 20 then 9 else
  if r = 21 then 8 else
  if r = 22 then 8 * (8) else
  if r = 23 then 8 * (1) else
  if r = 24 then 8 * (1) else
  0

def Bw1 (L n tr : Nat) (r : Nat) : Nat :=
  if r = 25 then L + 8 else
  if r = 26 then 2 * L + 8 else
  if r = 27 then bits n + 4 else
  if r = 28 then 8 * (L) else
  if r = 29 then L + 2 else
  if r = 31 then 3 else
  if r = 32 then 8 * (0) else
  if r = 33 then 4 else
  if r = 34 then bits n else
  if r = 35 then bits n + 4 else
  if r = 36 then 2 * L + bits n + 5 else
  if r = 37 then L + 33 else
  if r = 38 then 2 * L + 3 else
  if r = 40 then 1 else
  if r = 41 then 8 * (L + 1 + 2 * modulusLength n) else
  if r = 42 then 8 * (2 * L + 1 + 2 * modulusLength n) else
  if r = 44 then 1 else
  if r = 45 then 8 * (8) else
  if r = 46 then 1 else
  if r = 47 then 1 else
  0

def Bw2 (L n tr : Nat) (r : Nat) : Nat :=
  if r = 50 then 1 else
  if r = 51 then bits n else
  if r = 52 then bits n else
  if r = 53 then 1 else
  if r = 54 then bits n else
  if r = 55 then 2 * bits n else
  if r = 56 then 1 else
  if r = 57 then bits n else
  if r = 58 then 1 else
  if r = 59 then bits n else
  if r = 61 then 8 * (modulusLength n) else
  if r = 62 then 8 * (modulusLength n) else
  if r = 63 then 8 * (L + 1) else
  if r = 64 then 8 * (L + 1 + modulusLength n) else
  if r = 65 then 8 * (L + 1 + 2 * modulusLength n) else
  if r = 66 then 8 * (L) else
  if r = 67 then 8 * (L + 1) else
  if r = 70 then 8 * (L) else
  if r = 71 then 8 * (modulusLength n + L) else
  if r = 72 then 8 * (modulusLength n + L) else
  0

def Bw3 (L n tr : Nat) (r : Nat) : Nat :=
  if r = 73 then 8 * (modulusLength n) else
  if r = 74 then 8 * (modulusLength n + L) else
  if r = 75 then 8 * (modulusLength n + 2 * L) else
  if r = 76 then 8 * (modulusLength n) else
  if r = 77 then 8 * (modulusLength n + 1) else
  if r = 79 then 8 * (modulusLength n + L) else
  if r = 80 then 8 * (modulusLength n + L + 1) else
  if r = 81 then 8 * (1) else
  if r = 82 then 8 * (1) else
  if r = 83 then 8 * (1) else
  if r = 84 then 8 * (modulusLength n) else
  if r = 85 then 8 * (modulusLength n + 1) else
  if r = 86 then 8 * (modulusLength n + L) else
  if r = 87 then 8 * (2 * modulusLength n + L + 1) else
  if r = 88 then 8 * (modulusLength n) else
  if r = 89 then 8 * (L) else
  if r = 90 then bits n else
  if r = 91 then 8 * (4) else
  if r = 92 then 8 * (L + 4) else
  if r = 93 then bits n + L else
  0

def Bw4 (L n tr : Nat) (r : Nat) : Nat :=
  if r = 94 then 8 * (modulusLength n + L) else
  if r = 95 then 8 * (modulusLength n + 2 * L) else
  if r = 96 then 8 * (L) else
  if r = 97 then 8 * (L + 1) else
  if r = 100 then bits n + 4 else
  if r = 101 then bits n else
  if r = 102 then bits n + 4 else
  if r = 103 then L + bits n + 5 else
  if r = 104 then L + bits n + 5 else
  if r = 105 then bits n + 8 else
  if r = 106 then L + 2 else
  if r = 107 then 33 else
  if r = 108 then bits n else
  if r = 120 then 2 else
  if r = 121 then 15 else
  if r = 122 then 12 else
  if r = 123 then 7 else
  if r = 124 then 8 * (1) else
  if r = 125 then 3 else
  if r = 126 then bits n else
  if r = 130 then 8 * (L) else
  if r = 131 then 8 * (L + modulusLength n) else
  0

def Bw5 (L n tr : Nat) (r : Nat) : Nat :=
  if r = 132 then 8 * (L + modulusLength n + 8) else
  if r = 133 then 8 * (L + modulusLength n + L + 8) else
  if r = 134 then 8 * (L + 1) else
  if r = 140 then 1 else
  if r = 141 then bits n else
  if r = 142 then bits n else
  if r = 143 then 1 else
  if r = 144 then bits n else
  if r = 145 then bits n + 1 else
  if r = 146 then 1 else
  if r = 147 then bits n else
  if r = 148 then 1 else
  if r = 149 then bits n else
  if r = 150 then 8 * (L) else
  if r = 151 then 8 * (modulusLength n + L) else
  if r = 152 then 8 * (modulusLength n + L) else
  if r = 153 then 8 * (modulusLength n) else
  if r = 154 then 8 * (modulusLength n + L) else
  if r = 155 then 8 * (modulusLength n + 2 * L) else
  if r = 156 then 8 * (modulusLength n) else
  0

def Bw6 (L n tr : Nat) (r : Nat) : Nat :=
  if r = 157 then 8 * (modulusLength n + 1) else
  if r = 158 then 8 * (modulusLength n + 1 + (L)) else
  if r = 159 then 8 * (modulusLength n + L) else
  if r = 160 then 8 * (modulusLength n + L + 1) else
  if r = 161 then 8 * (1) else
  if r = 162 then 8 * (1) else
  if r = 163 then 8 * (1) else
  if r = 164 then 8 * (modulusLength n) else
  if r = 165 then 8 * (modulusLength n + 1) else
  if r = 166 then 8 * (modulusLength n + L) else
  if r = 167 then 8 * (2 * modulusLength n + L + 1) else
  if r = 168 then 8 * (modulusLength n) else
  if r = 169 then 8 * (L) else
  if r = 180 then bits n else
  if r = 181 then 8 * (4) else
  if r = 182 then 8 * (L + 4) else
  if r = 183 then bits n + L else
  if r = 184 then 8 * (modulusLength n + L) else
  if r = 185 then 8 * (modulusLength n + 2 * L) else
  if r = 186 then 8 * (L) else
  0

def Bw7 (L n tr : Nat) (r : Nat) : Nat :=
  if r = 187 then 8 * (L + 1) else
  if r = 203 then 1 else
  if r = 205 then bits n else
  if r = 206 then 1 else
  if r = 207 then 1 else
  if r = 208 then 1 else
  if r = 209 then 1 else
  if r = 210 then bits n else
  if r = 211 then 1 else
  if r = 212 then 2 else
  if r = 213 then 1 else
  if r = 214 then 1 else
  if r = 215 then 1 else
  if r = 216 then bits n else
  if r = 218 then 8 * (modulusLength n) else
  if r = 219 then 8 * modulusLength n else
  if r = 220 then 1 else
  if r = 221 then 8 * (L + modulusLength n) else
  if r = 222 then 1 else
  if r = 223 then 8 * modulusLength n else
  0

def Bw8 (L n tr : Nat) (r : Nat) : Nat :=
  if r = 224 then 8 * (modulusLength n) else
  if r = 225 then 1 else
  if r = 226 then 8 * (modulusLength n) else
  if r = 227 then 8 * (modulusLength n) else
  if r = 228 then 8 * (L) else
  if r = 229 then 8 * (modulusLength n) else
  if r = 230 then 1 else
  if r = 231 then 1 else
  if r = 232 then 1 else
  if r = 233 then 8 * (modulusLength n + L) else
  if r = 234 then bits n else
  if r = 235 then 8 * (4) else
  if r = 236 then 8 * (L + 4) else
  if r = 237 then 8 * (L + modulusLength n) else
  if r = 238 then 8 * (modulusLength n) else
  if r = 239 then 8 * (modulusLength n) else
  if r = 240 then 8 * (modulusLength n) else
  if r = 241 then 8 * (modulusLength n) else
  if r = 242 then 8 * (modulusLength n) else
  if r = 243 then 1 else
  0

def Bw9 (L n tr : Nat) (r : Nat) : Nat :=
  if r = 244 then 8 * (modulusLength n) else
  if r = 245 then 8 * (1) else
  if r = 246 then 1 else
  if r = 247 then 1 else
  if r = 248 then 8 * modulusLength n else
  if r = 249 then 8 * modulusLength n else
  if r = 250 then 8 * (modulusLength n) else
  if r = 251 then 8 * (L + modulusLength n + 8) else
  if r = 252 then 8 * (L + 2 * modulusLength n + 8) else
  if r = 253 then 8 * (L + modulusLength n) else
  if r = 260 then 1 else
  if r = 261 then bits n else
  if r = 262 then 1 else
  if r = 264 then bits n else
  if r = 265 then 8 * (modulusLength n) else
  if r = 266 then 8 * (modulusLength n) else
  if r = 267 then 1 else
  if r = 268 then 8 * modulusLength n else
  if r = 279 then 8 * modulusLength n else
  if r = 280 then 1 else
  0

def Bw10 (L n tr : Nat) (r : Nat) : Nat :=
  if r = 281 then bits n else
  if r = 285 then bits n else
  if r = 286 then 8 * modulusLength n else
  if r = 287 then bits n else
  if r = 288 then 8 * modulusLength n + bits n else
  if r = 289 then 8 * modulusLength n else
  if r = 290 then 8 * modulusLength n + bits n else
  if r = 291 then 8 * modulusLength n + bits n else
  if r = 292 then bits n else
  if r = 293 then 2 * bits n else
  if r = 294 then bits n else
  if r = 295 then 2 * bits n else
  if r = 296 then 2 * bits n else
  0

def Bw (L n tr : Nat) (r : Nat) : Nat :=
  if r ≤ 24 then Bw0 L n tr r else
  if r ≤ 47 then Bw1 L n tr r else
  if r ≤ 72 then Bw2 L n tr r else
  if r ≤ 93 then Bw3 L n tr r else
  if r ≤ 131 then Bw4 L n tr r else
  if r ≤ 156 then Bw5 L n tr r else
  if r ≤ 186 then Bw6 L n tr r else
  if r ≤ 223 then Bw7 L n tr r else
  if r ≤ 243 then Bw8 L n tr r else
  if r ≤ 280 then Bw9 L n tr r else
  Bw10 L n tr r

def Bg (L n tr Q S : Nat) (r : Nat) : Nat :=
  if r = 3 then 8 * (Q + 2 * modulusLength n + L + 8) else
  if r = 43 then 8 * (Q + 2 * modulusLength n + L + 8) else
  if r = 60 then 8 * (Q + 2 * modulusLength n + L + 8) else
  if r = 78 then 8 * (modulusLength n + 1 + (Q + 2 * modulusLength n + L + 8)) else
  if r = 200 then 8 * S else
  if r = 201 then 8 * S else
  if r = 202 then 8 * S else
  if r = 204 then 8 * S else
  if r = 263 then 8 * S else
  if r = 282 then 8 * S + bits n else
  Bw L n tr r

def BgW (L n tr S : Nat) (r : Nat) : Nat :=
  if r = 201 then min (8 * S) (8 * modulusLength n) else
  if r = 204 then min (8 * S) (8 * modulusLength n) else
  Bg L n tr 0 S r

def BgV (L n tr S : Nat) (r : Nat) : Nat :=
  if r = 263 then min (8 * S) (8 * modulusLength n) else
  if r = 282 then min (8 * S) (8 * modulusLength n) + bits n else
  BgW L n tr S r

def BgA (L n tr Q S : Nat) (r : Nat) : Nat :=
  if r = 285 then bits n else
  if r = 286 then 8 * modulusLength n else
  if r = 287 then bits n else
  if r = 288 then bits n else
  if r = 289 then 8 * modulusLength n else
  if r = 290 then bits n else
  if r = 291 then bits n else
  BgV L n tr S r

def BgB (L n tr Q S : Nat) (r : Nat) : Nat :=
  if r = 290 then bits n else
  if r = 291 then bits n else
  if r = 292 then bits n else
  if r = 293 then bits n else
  if r = 294 then bits n else
  if r = 295 then bits n else
  if r = 296 then bits n else
  Bg L n tr Q S r


theorem bg_0 (L n tr Q S : Nat) : Bg L n tr Q S 0 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_1 (L n tr Q S : Nat) : Bg L n tr Q S 1 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_2 (L n tr Q S : Nat) : Bg L n tr Q S 2 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_3 (L n tr Q S : Nat) : Bg L n tr Q S 3 = 8 * (Q + 2 * modulusLength n + L + 8) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_4 (L n tr Q S : Nat) : Bg L n tr Q S 4 = 8 * (L + modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_5 (L n tr Q S : Nat) : Bg L n tr Q S 5 = bits n + 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_7 (L n tr Q S : Nat) : Bg L n tr Q S 7 = bits tr := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_10 (L n tr Q S : Nat) : Bg L n tr Q S 10 = 0 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_11 (L n tr Q S : Nat) : Bg L n tr Q S 11 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_12 (L n tr Q S : Nat) : Bg L n tr Q S 12 = L := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_13 (L n tr Q S : Nat) : Bg L n tr Q S 13 = bits n + 4 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_14 (L n tr Q S : Nat) : Bg L n tr Q S 14 = bits n + 4 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_15 (L n tr Q S : Nat) : Bg L n tr Q S 15 = bits n + 4 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_16 (L n tr Q S : Nat) : Bg L n tr Q S 16 = L + bits n + 5 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_17 (L n tr Q S : Nat) : Bg L n tr Q S 17 = 2 * L + bits n + 5 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_19 (L n tr Q S : Nat) : Bg L n tr Q S 19 = bits n + 8 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_20 (L n tr Q S : Nat) : Bg L n tr Q S 20 = 9 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_21 (L n tr Q S : Nat) : Bg L n tr Q S 21 = 8 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_22 (L n tr Q S : Nat) : Bg L n tr Q S 22 = 8 * (8) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_23 (L n tr Q S : Nat) : Bg L n tr Q S 23 = 8 * (1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_24 (L n tr Q S : Nat) : Bg L n tr Q S 24 = 8 * (1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_25 (L n tr Q S : Nat) : Bg L n tr Q S 25 = L + 8 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_26 (L n tr Q S : Nat) : Bg L n tr Q S 26 = 2 * L + 8 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_27 (L n tr Q S : Nat) : Bg L n tr Q S 27 = bits n + 4 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_28 (L n tr Q S : Nat) : Bg L n tr Q S 28 = 8 * (L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_29 (L n tr Q S : Nat) : Bg L n tr Q S 29 = L + 2 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_31 (L n tr Q S : Nat) : Bg L n tr Q S 31 = 3 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_32 (L n tr Q S : Nat) : Bg L n tr Q S 32 = 8 * (0) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_33 (L n tr Q S : Nat) : Bg L n tr Q S 33 = 4 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_34 (L n tr Q S : Nat) : Bg L n tr Q S 34 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_35 (L n tr Q S : Nat) : Bg L n tr Q S 35 = bits n + 4 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_36 (L n tr Q S : Nat) : Bg L n tr Q S 36 = 2 * L + bits n + 5 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_37 (L n tr Q S : Nat) : Bg L n tr Q S 37 = L + 33 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_38 (L n tr Q S : Nat) : Bg L n tr Q S 38 = 2 * L + 3 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_40 (L n tr Q S : Nat) : Bg L n tr Q S 40 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_41 (L n tr Q S : Nat) : Bg L n tr Q S 41 = 8 * (L + 1 + 2 * modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_42 (L n tr Q S : Nat) : Bg L n tr Q S 42 = 8 * (2 * L + 1 + 2 * modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_43 (L n tr Q S : Nat) : Bg L n tr Q S 43 = 8 * (Q + 2 * modulusLength n + L + 8) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_44 (L n tr Q S : Nat) : Bg L n tr Q S 44 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_45 (L n tr Q S : Nat) : Bg L n tr Q S 45 = 8 * (8) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_46 (L n tr Q S : Nat) : Bg L n tr Q S 46 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_47 (L n tr Q S : Nat) : Bg L n tr Q S 47 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_50 (L n tr Q S : Nat) : Bg L n tr Q S 50 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_51 (L n tr Q S : Nat) : Bg L n tr Q S 51 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_52 (L n tr Q S : Nat) : Bg L n tr Q S 52 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_53 (L n tr Q S : Nat) : Bg L n tr Q S 53 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_54 (L n tr Q S : Nat) : Bg L n tr Q S 54 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_55 (L n tr Q S : Nat) : Bg L n tr Q S 55 = 2 * bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_56 (L n tr Q S : Nat) : Bg L n tr Q S 56 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_57 (L n tr Q S : Nat) : Bg L n tr Q S 57 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_58 (L n tr Q S : Nat) : Bg L n tr Q S 58 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_59 (L n tr Q S : Nat) : Bg L n tr Q S 59 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_60 (L n tr Q S : Nat) : Bg L n tr Q S 60 = 8 * (Q + 2 * modulusLength n + L + 8) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_61 (L n tr Q S : Nat) : Bg L n tr Q S 61 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_62 (L n tr Q S : Nat) : Bg L n tr Q S 62 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_63 (L n tr Q S : Nat) : Bg L n tr Q S 63 = 8 * (L + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_64 (L n tr Q S : Nat) : Bg L n tr Q S 64 = 8 * (L + 1 + modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_65 (L n tr Q S : Nat) : Bg L n tr Q S 65 = 8 * (L + 1 + 2 * modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_66 (L n tr Q S : Nat) : Bg L n tr Q S 66 = 8 * (L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_67 (L n tr Q S : Nat) : Bg L n tr Q S 67 = 8 * (L + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_70 (L n tr Q S : Nat) : Bg L n tr Q S 70 = 8 * (L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_71 (L n tr Q S : Nat) : Bg L n tr Q S 71 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_72 (L n tr Q S : Nat) : Bg L n tr Q S 72 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_73 (L n tr Q S : Nat) : Bg L n tr Q S 73 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_74 (L n tr Q S : Nat) : Bg L n tr Q S 74 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_75 (L n tr Q S : Nat) : Bg L n tr Q S 75 = 8 * (modulusLength n + 2 * L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_76 (L n tr Q S : Nat) : Bg L n tr Q S 76 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_77 (L n tr Q S : Nat) : Bg L n tr Q S 77 = 8 * (modulusLength n + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_78 (L n tr Q S : Nat) : Bg L n tr Q S 78 = 8 * (modulusLength n + 1 + (Q + 2 * modulusLength n + L + 8)) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_79 (L n tr Q S : Nat) : Bg L n tr Q S 79 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_80 (L n tr Q S : Nat) : Bg L n tr Q S 80 = 8 * (modulusLength n + L + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_81 (L n tr Q S : Nat) : Bg L n tr Q S 81 = 8 * (1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_82 (L n tr Q S : Nat) : Bg L n tr Q S 82 = 8 * (1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_83 (L n tr Q S : Nat) : Bg L n tr Q S 83 = 8 * (1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_84 (L n tr Q S : Nat) : Bg L n tr Q S 84 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_85 (L n tr Q S : Nat) : Bg L n tr Q S 85 = 8 * (modulusLength n + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_86 (L n tr Q S : Nat) : Bg L n tr Q S 86 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_87 (L n tr Q S : Nat) : Bg L n tr Q S 87 = 8 * (2 * modulusLength n + L + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_88 (L n tr Q S : Nat) : Bg L n tr Q S 88 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_89 (L n tr Q S : Nat) : Bg L n tr Q S 89 = 8 * (L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_90 (L n tr Q S : Nat) : Bg L n tr Q S 90 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_91 (L n tr Q S : Nat) : Bg L n tr Q S 91 = 8 * (4) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_92 (L n tr Q S : Nat) : Bg L n tr Q S 92 = 8 * (L + 4) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_93 (L n tr Q S : Nat) : Bg L n tr Q S 93 = bits n + L := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_94 (L n tr Q S : Nat) : Bg L n tr Q S 94 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_95 (L n tr Q S : Nat) : Bg L n tr Q S 95 = 8 * (modulusLength n + 2 * L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_96 (L n tr Q S : Nat) : Bg L n tr Q S 96 = 8 * (L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_97 (L n tr Q S : Nat) : Bg L n tr Q S 97 = 8 * (L + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_100 (L n tr Q S : Nat) : Bg L n tr Q S 100 = bits n + 4 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_101 (L n tr Q S : Nat) : Bg L n tr Q S 101 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_102 (L n tr Q S : Nat) : Bg L n tr Q S 102 = bits n + 4 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_103 (L n tr Q S : Nat) : Bg L n tr Q S 103 = L + bits n + 5 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_104 (L n tr Q S : Nat) : Bg L n tr Q S 104 = L + bits n + 5 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_105 (L n tr Q S : Nat) : Bg L n tr Q S 105 = bits n + 8 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_106 (L n tr Q S : Nat) : Bg L n tr Q S 106 = L + 2 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_107 (L n tr Q S : Nat) : Bg L n tr Q S 107 = 33 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_120 (L n tr Q S : Nat) : Bg L n tr Q S 120 = 2 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_121 (L n tr Q S : Nat) : Bg L n tr Q S 121 = 15 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_122 (L n tr Q S : Nat) : Bg L n tr Q S 122 = 12 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_123 (L n tr Q S : Nat) : Bg L n tr Q S 123 = 7 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_124 (L n tr Q S : Nat) : Bg L n tr Q S 124 = 8 * (1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_125 (L n tr Q S : Nat) : Bg L n tr Q S 125 = 3 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_108 (L n tr Q S : Nat) : Bg L n tr Q S 108 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_126 (L n tr Q S : Nat) : Bg L n tr Q S 126 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_130 (L n tr Q S : Nat) : Bg L n tr Q S 130 = 8 * (L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_131 (L n tr Q S : Nat) : Bg L n tr Q S 131 = 8 * (L + modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_132 (L n tr Q S : Nat) : Bg L n tr Q S 132 = 8 * (L + modulusLength n + 8) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_133 (L n tr Q S : Nat) : Bg L n tr Q S 133 = 8 * (L + modulusLength n + L + 8) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_134 (L n tr Q S : Nat) : Bg L n tr Q S 134 = 8 * (L + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_140 (L n tr Q S : Nat) : Bg L n tr Q S 140 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_141 (L n tr Q S : Nat) : Bg L n tr Q S 141 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_142 (L n tr Q S : Nat) : Bg L n tr Q S 142 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_143 (L n tr Q S : Nat) : Bg L n tr Q S 143 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_144 (L n tr Q S : Nat) : Bg L n tr Q S 144 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_145 (L n tr Q S : Nat) : Bg L n tr Q S 145 = bits n + 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_146 (L n tr Q S : Nat) : Bg L n tr Q S 146 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_147 (L n tr Q S : Nat) : Bg L n tr Q S 147 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_148 (L n tr Q S : Nat) : Bg L n tr Q S 148 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_149 (L n tr Q S : Nat) : Bg L n tr Q S 149 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_150 (L n tr Q S : Nat) : Bg L n tr Q S 150 = 8 * (L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_151 (L n tr Q S : Nat) : Bg L n tr Q S 151 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_152 (L n tr Q S : Nat) : Bg L n tr Q S 152 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_153 (L n tr Q S : Nat) : Bg L n tr Q S 153 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_154 (L n tr Q S : Nat) : Bg L n tr Q S 154 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_155 (L n tr Q S : Nat) : Bg L n tr Q S 155 = 8 * (modulusLength n + 2 * L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_156 (L n tr Q S : Nat) : Bg L n tr Q S 156 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_157 (L n tr Q S : Nat) : Bg L n tr Q S 157 = 8 * (modulusLength n + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_158 (L n tr Q S : Nat) : Bg L n tr Q S 158 = 8 * (modulusLength n + 1 + (L)) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_159 (L n tr Q S : Nat) : Bg L n tr Q S 159 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_160 (L n tr Q S : Nat) : Bg L n tr Q S 160 = 8 * (modulusLength n + L + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_161 (L n tr Q S : Nat) : Bg L n tr Q S 161 = 8 * (1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_162 (L n tr Q S : Nat) : Bg L n tr Q S 162 = 8 * (1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_163 (L n tr Q S : Nat) : Bg L n tr Q S 163 = 8 * (1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_164 (L n tr Q S : Nat) : Bg L n tr Q S 164 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_165 (L n tr Q S : Nat) : Bg L n tr Q S 165 = 8 * (modulusLength n + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_166 (L n tr Q S : Nat) : Bg L n tr Q S 166 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_167 (L n tr Q S : Nat) : Bg L n tr Q S 167 = 8 * (2 * modulusLength n + L + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_168 (L n tr Q S : Nat) : Bg L n tr Q S 168 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_169 (L n tr Q S : Nat) : Bg L n tr Q S 169 = 8 * (L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_180 (L n tr Q S : Nat) : Bg L n tr Q S 180 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_181 (L n tr Q S : Nat) : Bg L n tr Q S 181 = 8 * (4) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_182 (L n tr Q S : Nat) : Bg L n tr Q S 182 = 8 * (L + 4) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_183 (L n tr Q S : Nat) : Bg L n tr Q S 183 = bits n + L := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_184 (L n tr Q S : Nat) : Bg L n tr Q S 184 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_185 (L n tr Q S : Nat) : Bg L n tr Q S 185 = 8 * (modulusLength n + 2 * L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_186 (L n tr Q S : Nat) : Bg L n tr Q S 186 = 8 * (L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_187 (L n tr Q S : Nat) : Bg L n tr Q S 187 = 8 * (L + 1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_200 (L n tr Q S : Nat) : Bg L n tr Q S 200 = 8 * S := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_201 (L n tr Q S : Nat) : Bg L n tr Q S 201 = 8 * S := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_202 (L n tr Q S : Nat) : Bg L n tr Q S 202 = 8 * S := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_203 (L n tr Q S : Nat) : Bg L n tr Q S 203 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_204 (L n tr Q S : Nat) : Bg L n tr Q S 204 = 8 * S := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_205 (L n tr Q S : Nat) : Bg L n tr Q S 205 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_206 (L n tr Q S : Nat) : Bg L n tr Q S 206 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_207 (L n tr Q S : Nat) : Bg L n tr Q S 207 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_208 (L n tr Q S : Nat) : Bg L n tr Q S 208 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_209 (L n tr Q S : Nat) : Bg L n tr Q S 209 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_210 (L n tr Q S : Nat) : Bg L n tr Q S 210 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_211 (L n tr Q S : Nat) : Bg L n tr Q S 211 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_212 (L n tr Q S : Nat) : Bg L n tr Q S 212 = 2 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_213 (L n tr Q S : Nat) : Bg L n tr Q S 213 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_214 (L n tr Q S : Nat) : Bg L n tr Q S 214 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_215 (L n tr Q S : Nat) : Bg L n tr Q S 215 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_216 (L n tr Q S : Nat) : Bg L n tr Q S 216 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_218 (L n tr Q S : Nat) : Bg L n tr Q S 218 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_219 (L n tr Q S : Nat) : Bg L n tr Q S 219 = 8 * modulusLength n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_220 (L n tr Q S : Nat) : Bg L n tr Q S 220 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_221 (L n tr Q S : Nat) : Bg L n tr Q S 221 = 8 * (L + modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_222 (L n tr Q S : Nat) : Bg L n tr Q S 222 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_223 (L n tr Q S : Nat) : Bg L n tr Q S 223 = 8 * modulusLength n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_224 (L n tr Q S : Nat) : Bg L n tr Q S 224 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_225 (L n tr Q S : Nat) : Bg L n tr Q S 225 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_226 (L n tr Q S : Nat) : Bg L n tr Q S 226 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_227 (L n tr Q S : Nat) : Bg L n tr Q S 227 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_228 (L n tr Q S : Nat) : Bg L n tr Q S 228 = 8 * (L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_229 (L n tr Q S : Nat) : Bg L n tr Q S 229 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_230 (L n tr Q S : Nat) : Bg L n tr Q S 230 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_231 (L n tr Q S : Nat) : Bg L n tr Q S 231 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_232 (L n tr Q S : Nat) : Bg L n tr Q S 232 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_233 (L n tr Q S : Nat) : Bg L n tr Q S 233 = 8 * (modulusLength n + L) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_234 (L n tr Q S : Nat) : Bg L n tr Q S 234 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_235 (L n tr Q S : Nat) : Bg L n tr Q S 235 = 8 * (4) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_236 (L n tr Q S : Nat) : Bg L n tr Q S 236 = 8 * (L + 4) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_237 (L n tr Q S : Nat) : Bg L n tr Q S 237 = 8 * (L + modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_238 (L n tr Q S : Nat) : Bg L n tr Q S 238 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_239 (L n tr Q S : Nat) : Bg L n tr Q S 239 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_240 (L n tr Q S : Nat) : Bg L n tr Q S 240 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_241 (L n tr Q S : Nat) : Bg L n tr Q S 241 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_242 (L n tr Q S : Nat) : Bg L n tr Q S 242 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_243 (L n tr Q S : Nat) : Bg L n tr Q S 243 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_244 (L n tr Q S : Nat) : Bg L n tr Q S 244 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_245 (L n tr Q S : Nat) : Bg L n tr Q S 245 = 8 * (1) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_246 (L n tr Q S : Nat) : Bg L n tr Q S 246 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_247 (L n tr Q S : Nat) : Bg L n tr Q S 247 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_248 (L n tr Q S : Nat) : Bg L n tr Q S 248 = 8 * modulusLength n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_249 (L n tr Q S : Nat) : Bg L n tr Q S 249 = 8 * modulusLength n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_250 (L n tr Q S : Nat) : Bg L n tr Q S 250 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_251 (L n tr Q S : Nat) : Bg L n tr Q S 251 = 8 * (L + modulusLength n + 8) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_252 (L n tr Q S : Nat) : Bg L n tr Q S 252 = 8 * (L + 2 * modulusLength n + 8) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_253 (L n tr Q S : Nat) : Bg L n tr Q S 253 = 8 * (L + modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_260 (L n tr Q S : Nat) : Bg L n tr Q S 260 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_261 (L n tr Q S : Nat) : Bg L n tr Q S 261 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_262 (L n tr Q S : Nat) : Bg L n tr Q S 262 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_263 (L n tr Q S : Nat) : Bg L n tr Q S 263 = 8 * S := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_264 (L n tr Q S : Nat) : Bg L n tr Q S 264 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_265 (L n tr Q S : Nat) : Bg L n tr Q S 265 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_266 (L n tr Q S : Nat) : Bg L n tr Q S 266 = 8 * (modulusLength n) := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_267 (L n tr Q S : Nat) : Bg L n tr Q S 267 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_268 (L n tr Q S : Nat) : Bg L n tr Q S 268 = 8 * modulusLength n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_279 (L n tr Q S : Nat) : Bg L n tr Q S 279 = 8 * modulusLength n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_280 (L n tr Q S : Nat) : Bg L n tr Q S 280 = 1 := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_281 (L n tr Q S : Nat) : Bg L n tr Q S 281 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_282 (L n tr Q S : Nat) : Bg L n tr Q S 282 = 8 * S + bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_285 (L n tr Q S : Nat) : Bg L n tr Q S 285 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_286 (L n tr Q S : Nat) : Bg L n tr Q S 286 = 8 * modulusLength n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_287 (L n tr Q S : Nat) : Bg L n tr Q S 287 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_288 (L n tr Q S : Nat) : Bg L n tr Q S 288 = 8 * modulusLength n + bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_289 (L n tr Q S : Nat) : Bg L n tr Q S 289 = 8 * modulusLength n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_290 (L n tr Q S : Nat) : Bg L n tr Q S 290 = 8 * modulusLength n + bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_291 (L n tr Q S : Nat) : Bg L n tr Q S 291 = 8 * modulusLength n + bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_292 (L n tr Q S : Nat) : Bg L n tr Q S 292 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_293 (L n tr Q S : Nat) : Bg L n tr Q S 293 = 2 * bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_294 (L n tr Q S : Nat) : Bg L n tr Q S 294 = bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_295 (L n tr Q S : Nat) : Bg L n tr Q S 295 = 2 * bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

theorem bg_296 (L n tr Q S : Nat) : Bg L n tr Q S 296 = 2 * bits n := by
  simp only [Bg, Bw, Bw0, Bw1, Bw2, Bw3, Bw4, Bw5, Bw6, Bw7, Bw8, Bw9, Bw10, ↓reduceIte,
    Nat.reduceLeDiff, Nat.reduceEqDiff]

macro "bg_simp" : tactic => `(tactic| (
  try simp only [BgA, BgB, BgV, BgW, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceDiv, rN, rE, rY, rIn, rOut, rRes, rTries, c0, c1, cL, cK, cEm, cMLen, cB,
    cBL, cUnused, c256, cBC, cZeros8, cByte1, cByte0, cL8, c2L8, cPs, cPadL, cL1, c4, cEmpty, c8,
    cBits, cMLen1, cBLm, cMaxMask, c2L2, c2, c16385, c3073, c65, cByteBC, c7, cTop]
  try simp only [bg_0, bg_1, bg_2, bg_3, bg_4, bg_5, bg_7, bg_10, bg_11, bg_12, bg_13, bg_14, bg_15, bg_16, bg_17, bg_19, bg_20, bg_21, bg_22, bg_23, bg_24, bg_25, bg_26, bg_27, bg_28, bg_29, bg_31, bg_32, bg_33, bg_34]
  try simp only [bg_35, bg_36, bg_37, bg_38, bg_40, bg_41, bg_42, bg_43, bg_44, bg_45, bg_46, bg_47, bg_50, bg_51, bg_52, bg_53, bg_54, bg_55, bg_56, bg_57, bg_58, bg_59, bg_60, bg_61, bg_62, bg_63, bg_64, bg_65, bg_66, bg_67]
  try simp only [bg_70, bg_71, bg_72, bg_73, bg_74, bg_75, bg_76, bg_77, bg_78, bg_79, bg_80, bg_81, bg_82, bg_83, bg_84, bg_85, bg_86, bg_87, bg_88, bg_89, bg_90, bg_91, bg_92, bg_93, bg_94, bg_95, bg_96, bg_97, bg_100, bg_101]
  try simp only [bg_102, bg_103, bg_104, bg_105, bg_106, bg_107, bg_108, bg_126, bg_120, bg_121, bg_122, bg_123, bg_124, bg_125, bg_130, bg_131, bg_132, bg_133, bg_134, bg_140, bg_141, bg_142, bg_143, bg_144, bg_145, bg_146, bg_147, bg_148, bg_149, bg_150, bg_151, bg_152]
  try simp only [bg_153, bg_154, bg_155, bg_156, bg_157, bg_158, bg_159, bg_160, bg_161, bg_162, bg_163, bg_164, bg_165, bg_166, bg_167, bg_168, bg_169, bg_180, bg_181, bg_182, bg_183, bg_184, bg_185, bg_186, bg_187, bg_200, bg_201, bg_202, bg_203, bg_204]
  try simp only [bg_205, bg_206, bg_207, bg_208, bg_209, bg_210, bg_211, bg_212, bg_213, bg_214, bg_215, bg_216, bg_218, bg_219, bg_220, bg_221, bg_222, bg_223, bg_224, bg_225, bg_226, bg_227, bg_228, bg_229, bg_230, bg_231, bg_232, bg_233, bg_234, bg_235]
  try simp only [bg_236, bg_237, bg_238, bg_239, bg_240, bg_241, bg_242, bg_243, bg_244, bg_245, bg_246, bg_247, bg_248, bg_249, bg_250, bg_251, bg_252, bg_253, bg_260, bg_261, bg_262, bg_263, bg_264, bg_265, bg_266, bg_267, bg_268, bg_279, bg_280, bg_281]
  try simp only [bg_282, bg_285, bg_286, bg_287, bg_288, bg_289, bg_290, bg_291, bg_292, bg_293, bg_294, bg_295, bg_296]
  ))

set_option hygiene false in
macro "nt" : tactic => `(tactic| first
  | (show _ ∉ _; decide)
  | (show ∀ r ∈ _, r ∉ _; decide)
  | (show _ ≠ _; decide)
  | exact notin1 hT (by decide)
  | exact notin_of hT (by decide))

macro "wj" : tactic => `(tactic| first | exact fun _ h => h | exact fun _ h => h.1)

set_option hygiene false in
macro "bnd" : tactic => `(tactic| (
  try bg_simp
  try simp only [cw]
  all_goals
    have h_1 := mgfBlocks_le L n
    have h_2 := mgfBlocks_mul_le L n
    have h_3 := one_le_bits hn
    simp only [modulusLength, Spec.ceilDiv, emLen, maskLen] at h_1 h_2 ⊢
    try simp only [Spec.ceilDiv] at *
    omega))

set_option hygiene false in
macro "cv" : tactic => `(tactic| (
  intro v hv
  have hC : Consts L n e y v.1 := by first | exact hv.consts | exact hv.1.consts
  simp only [hC.hL, hC.hMLen, hC.h8, hC.h1, hC.hEm, hC.hK, hC.hPs, hC.hMLen1, hC.hBLm, hC.hBL,
    hC.h4, hC.hL8, hC.h0, hC.hB, hC.hUnused, toNat_num]
  all_goals bnd))

macro "ob" : tactic => `(tactic| first
  | ((with_reducible apply ob_lt) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_eq) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_add) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_sub) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_div) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_mod_n) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_mod) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_powMod_n) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_mul_flag) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_mul) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_gcd) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_modInv) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_bits) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_length) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_append) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_take_c); cv)
  | ((with_reducible apply ob_take) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_drop) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_xor) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_xor_l) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_clearTop) <;> first | nt | wj | bnd)
  | ((with_reducible apply ob_i2osp_c); cv)
  | ((with_reducible apply ob_os2ip) <;> first | nt | wj | bnd))

macro "jt" : tactic => `(tactic| first
  | exact fun _ x h => WInv.upd h (by decide) x
  | exact fun _ h => WInv.upd h (by decide) _)

macro "hk" : tactic => `(tactic| first | exact Or.inr (by decide) | exact Or.inl rfl)

macro "stmt_simp" : tactic => `(tactic| simp only [block_cons₂, block_one, copy, lit, litBytes,
  Inverter.hashFresh, Inverter.sampleRep, Inverter.program, Inverter.hashMiss, Inverter.hashEmbed,
  Inverter.signEmbed, Inverter.verifyDB, Inverter.invertByFactor])

set_option hygiene false in
macro "plin" : tactic => `(tactic| (
  simp only [List.map, Op.priceT, Op.price, linear, List.sum_cons, List.sum_nil]
  bnd))

set_option hygiene false in
macro "pprod" : tactic => `(tactic| (
  simp only [List.map, Op.priceT, Op.price]
  first
    | ((with_reducible refine prod_le2 ?_ ?_) <;> bnd)
    | ((with_reducible refine prod_leS ?_ ?_) <;> bnd)))

set_option hygiene false in
macro "psmall" : tactic => `(tactic| (
  simp only [List.map, Op.priceT, Op.price]
  bnd))

set_option hygiene false in
macro "ppow" : tactic => `(tactic| (
  simp only [List.map, Op.priceT, Op.price]
  first
    | ((with_reducible refine pow_le2 ?_ ?_ ?_ ?_ ?_) <;> bnd)
    | ((with_reducible refine pow_leS ?_ ?_ ?_ ?_ ?_) <;> bnd)))

set_option hygiene false in
macro "pmac" : tactic => `(tactic| (
  simp only [List.map, Op.priceT, Op.price]
  first
    | ((with_reducible refine bits_le2 ?_) <;> bnd)
    | ((with_reducible refine gcd_le2 ?_ ?_) <;> bnd)
    | ((with_reducible refine modInv_le1 ?_ ?_ ?_) <;> bnd)
    | ((with_reducible refine modInv_le2 ?_ ?_ ?_) <;> bnd)
    | ((with_reducible refine clearTop_le ?_ ?_) <;> bnd)))

set_option hygiene false in
macro "pmacs" j:tacticSeq : tactic => `(tactic| first
  | ((with_reducible refine pc_op (C := 256 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | $j | ob | pmac)
  | ((with_reducible refine pc_opE (C := 256 * cw L n tr) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | $j | ob | pmac)
  | ((with_reducible refine pc_op (C := 320 * (cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | $j | ob | pmac)
  | ((with_reducible refine pc_opE (C := 320 * (cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | $j | ob | pmac)
  | ((with_reducible refine pc_op (C := 512 * (cw L n tr * cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | $j | ob | pmac)
  | ((with_reducible refine pc_opE (C := 512 * (cw L n tr * cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | $j | ob | pmac)
  | ((with_reducible refine pc_op (C := 410 * (cw L n tr * cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | $j | ob | pmac)
  | ((with_reducible refine pc_opE (C := 410 * (cw L n tr * cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | $j | ob | pmac)
  | ((with_reducible refine pc_op (C := 4096 * (cw L n tr * cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | $j | ob | pmac)
  | ((with_reducible refine pc_opE (C := 4096 * (cw L n tr * cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | $j | ob | pmac))

set_option hygiene false in
macro "pstepA" : tactic => `(tactic| first
  | with_reducible exact pc_skip
  | ((with_reducible refine pc_op (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | plin)
  | ((with_reducible refine pc_opE (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | plin)
  | ((with_reducible refine pc_op (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | psmall)
  | ((with_reducible refine pc_opE (C := 4 * (cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | pprod)
  | ((with_reducible refine pc_opE (C := 200 * (cw L n tr * cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | ppow)
  | ((with_reducible refine pc_opE (C := 16 * cw L n tr + Q) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | plin)
  | ((with_reducible refine pc_op (C := 16 * cw L n tr + Q) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | plin)
  | ((with_reducible refine pc_opE (C := 16 * cw L n tr + 2 * Q) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | plin)
  | ((with_reducible refine pc_op (C := 16 * cw L n tr + 2 * Q) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | plin)
  | ((with_reducible refine pc_opE (C := 16 * cw L n tr + 3 * Q) ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | plin)
  | ((with_reducible refine pc_op (C := 16 * cw L n tr + 3 * Q) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | plin)
  | ((with_reducible refine pc_op (C := 16 * cw L n tr + S) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | plin)
  | ((with_reducible refine pc_op (C := 16 * cw L n tr + 2 * S) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | plin)
  | ((with_reducible refine pc_op (C := 16 * cw L n tr + 3 * S) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | plin)
  | ((with_reducible refine pc_op (C := 4 * (cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | pprod)
  | ((with_reducible refine pc_op (C := cw L n tr * S + cw L n tr * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | pprod)
  | ((with_reducible refine pc_op (C := 200 * (cw L n tr * cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | ppow)
  | ((with_reducible refine pc_op (C := cw L n tr * S + 200 * (cw L n tr * cw L n tr * cw L n tr)) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | hk | jt | ob | ppow)
  | pmacs jt
  | ((with_reducible refine pc_const (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ ?_) <;>
      first
        | nt
        | jt
        | (simp only [bsize, List.length_cons, List.length_nil, List.length_replicate]; bnd)
        | (simp only [Val.size, List.length_cons, List.length_nil, List.length_replicate]; bnd)
        | (simp only [bsize]; exact (bits_le_self _).trans (by bnd))
        | exact le_trans (Nat.add_le_add_right (size_num_le _) 1) (by bnd))
  | ((with_reducible refine pc_sample (C := 16 * cw L n tr) ?_ ?_ ?_ ?_ (ob_sample_n (L := L) (n := n) (e := e) (y := y) ?_ ?_) ?_) <;>
      first | nt | jt | wj | bnd)
  | ((with_reducible refine pc_sampleBytes (C := 64 * cw L n tr) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      first | nt | jt | cv | bnd)
  | ((with_reducible refine pc_lookup (C := 48 * cw L n tr) ?_ ?_ ?_ ?_ (ob_lookup0 (L := L) (n := n) (e := e) (y := y) ?_ ?_) ?_) <;> first | nt | jt | wj | bnd)
  | ((with_reducible refine pc_lookup (C := 48 * cw L n tr + 3 * Q) ?_ ?_ ?_ ?_ (ob_lookup0 (L := L) (n := n) (e := e) (y := y) ?_ ?_) ?_) <;> first | nt | jt | wj | bnd)
  | ((with_reducible refine pc_lookup (C := 48 * cw L n tr) ?_ ?_ ?_ ?_ (ob_lookup1 (L := L) (n := n) (e := e) (y := y) ?_ ?_) ?_) <;> first | nt | jt | wj | bnd)
  | ((with_reducible refine pc_lookup (C := 48 * cw L n tr + 3 * Q) ?_ ?_ ?_ ?_ (ob_lookup1 (L := L) (n := n) (e := e) (y := y) ?_ ?_) ?_) <;> first | nt | jt | wj | bnd)
  | ((with_reducible refine pc_insert (C := 96 * cw L n tr) ?_ ?_ (ins0_inv ?_ ?_) ?_) <;> first | nt | wj | bnd)
  | ((with_reducible refine pc_insert (C := 96 * cw L n tr + 5 * Q) ?_ ?_ (ins0_inv ?_ ?_) ?_) <;> first | nt | wj | bnd)
  | ((with_reducible refine pc_insert (C := 96 * cw L n tr) ?_ ?_ (ins1_inv ?_ ?_) ?_) <;> first | nt | wj | bnd)
  | ((with_reducible refine pc_insert (C := 96 * cw L n tr + 5 * Q) ?_ ?_ (ins1_inv ?_ ?_) ?_) <;> first | nt | wj | bnd))

macro "pstep" : tactic => `(tactic| first
  | ((with_reducible apply pc_seqJ); (· pstepA))
  | ((with_reducible apply pc_seq); (· pstepA))
  | with_reducible apply pc_ite
  | with_reducible apply pc_seq
  | pstepA)

variable {tr Q S K : Nat}

example (hn : 0 < n) : PC K (WInv L n e y) (WInv L n e y) (Bg L n tr Q S) [4, 43, 60, 78]
    [4, 43, 60, 78] (192 * cw L n tr + 5 * Q) hashFresh := by
  apply pc_fin
  · stmt_simp
    repeat' pstep
  · omega
  · decide

end RsaPss.Proofs.Mach
