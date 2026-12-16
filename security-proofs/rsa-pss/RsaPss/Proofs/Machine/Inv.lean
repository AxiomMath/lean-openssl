module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Tactic
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import IntegerEncodingTheorems
import all IntegerEncoding
import all Endian
import all RsaVerify
import all CeilDiv

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

variable (L n e y : Nat)

structure Consts (r : Nat → Val) : Prop where
  hn : r rN = .num n
  he : r rE = .num e
  hy : r rY = .num y
  h0 : r c0 = .num 0
  h1 : r c1 = .num 1
  h2 : r c2 = .num 2
  h4 : r c4 = .num 4
  h7 : r c7 = .num 7
  h8 : r c8 = .num 8
  h256 : r c256 = .num 256
  hBC : r cBC = .num 0xbc
  hL : r cL = .num L
  hL8 : r cL8 = .num (L + 8)
  h2L8 : r c2L8 = .num (2 * L + 8)
  hL1 : r cL1 = .num (L + 1)
  h2L2 : r c2L2 = .num (2 * L + 2)
  h16385 : r c16385 = .num 16385
  h3073 : r c3073 = .num 3073
  h65 : r c65 = .num 65
  hMaxMask : r cMaxMask = .num (2 ^ 32 * L)
  hZeros8 : r cZeros8 = .bytes (List.replicate 8 0)
  hByte1 : r cByte1 = .bytes [1]
  hByte0 : r cByte0 = .bytes [0]
  hByteBC : r cByteBC = .bytes [0xbc]
  hEmpty : r cEmpty = .bytes []
  hPadL : r cPadL = .bytes (List.replicate L 0)
  hBits : r cBits = .num (bits n)
  hTop : r cTop = .num (2 ^ (bits n - 1))
  hK : r cK = .num (modulusLength n)
  hEm : r cEm = .num (emLen n)
  hMLen : r cMLen = .num (maskLen L n)
  hB : r cB = .num (mgfBlocks L n)
  hBL : r cBL = .num (mgfBlocks L n * L)
  hUnused : r cUnused = .num (8 * emLen n - (bits n - 1))
  hPs : r cPs = .num (emLen n - (2 * L + 2))
  hMLen1 : r cMLen1 = .num (maskLen L n - 1)
  hBLm : r cBLm = .num (mgfBlocks L n * L - maskLen L n)

def constRegs : List Nat :=
  [rN, rE, rY, c0, c1, c2, c4, c7, c8, c256, cBC, cL, cL8, c2L8, cL1, c2L2, c16385, c3073, c65,
    cMaxMask, cZeros8, cByte1, cByte0, cByteBC, cEmpty, cPadL, cBits, cTop, cK, cEm, cMLen, cB, cBL,
    cUnused, cPs, cMLen1, cBLm]

variable {L n e y} in
theorem Consts.of_eq {r r' : Nat → Val} (h : Consts L n e y r)
    (heq : ∀ x ∈ constRegs, r' x = r x) : Consts L n e y r' := by
  have g : ∀ x, x ∈ constRegs → r' x = r x := heq
  constructor <;> rw [g _ (by decide)] <;>
    first
    | exact h.hn | exact h.he | exact h.hy | exact h.h0 | exact h.h1 | exact h.h2 | exact h.h4
    | exact h.h7 | exact h.h8 | exact h.h256 | exact h.hBC | exact h.hL | exact h.hL8
    | exact h.h2L8 | exact h.hL1 | exact h.h2L2 | exact h.h16385 | exact h.h3073 | exact h.h65
    | exact h.hMaxMask | exact h.hZeros8 | exact h.hByte1 | exact h.hByte0 | exact h.hByteBC
    | exact h.hEmpty | exact h.hPadL | exact h.hBits | exact h.hTop | exact h.hK | exact h.hEm | exact h.hMLen
    | exact h.hB | exact h.hBL | exact h.hUnused | exact h.hPs | exact h.hMLen1 | exact h.hBLm

variable {L n e y} in
@[simp] theorem consts_update {r : Nat → Val} {d : Nat} (hd : d ∉ constRegs) (x : Val) :
    Consts L n e y (Function.update r d x) ↔ Consts L n e y r := by
  have g : ∀ s ∈ constRegs, Function.update r d x s = r s := fun s hs =>
    Function.update_of_ne (fun h : s = d => hd (h ▸ hs)) _ _
  refine ⟨fun h => h.of_eq fun s hs => (g s hs).symm, fun h => h.of_eq g⟩

def bytesOf (x : Nat) : List UInt8 := (i2osp x (modulusLength n)).getD []

def enc : List UInt8 × Vector UInt8 L × Option (Nat × Nat) → List UInt8 × List UInt8
  | (X, h, none) => (X, h.toList ++ [0])
  | (X, h, some (x, y)) => (X, h.toList ++ [1] ++ bytesOf n x ++ bytesOf n y)

def idx : List UInt8 × Vector UInt8 L × Option (Nat × Nat) → Option (List UInt8 × List UInt8)
  | (_, _, none) => none
  | (_, _, some (x, y)) => some (bytesOf n y, bytesOf n x)

structure Good (v : View) (T : Table L) (t : Nat) : Prop where
  consts : Consts L n e y v.1
  tries : v.1 rTries = .num t
  tab0 : v.2 0 = T.map (enc L n)
  tab1 : v.2 1 = T.filterMap (idx L n)
  small : ∀ X h x y', (X, h, some (x, y')) ∈ T → x < n ∧ y' < n

theorem n_le_pow (n : Nat) : n ≤ 256 ^ modulusLength n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have h1 : n < 2 ^ bits n := (bits_le_iff n (bits n)).1 le_rfl
  have h2 : bits n ≤ 8 * modulusLength n := by
    simp only [modulusLength, Spec.ceilDiv]; omega
  calc n ≤ 2 ^ bits n := h1.le
    _ ≤ 2 ^ (8 * modulusLength n) := Nat.pow_le_pow_right (by norm_num) h2
    _ = 256 ^ modulusLength n := by rw [pow_mul]; norm_num

theorem bytesOf_spec {x : Nat} (hx : x < n) :
    (bytesOf n x).length = modulusLength n ∧ os2ip (bytesOf n x) = x := by
  have hlt : x < 256 ^ modulusLength n := lt_of_lt_of_le hx (n_le_pow n)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (i2osp_isSome_of_lt hlt)
  simp only [bytesOf, hc, Option.getD_some]
  exact ⟨length_i2osp hc, os2ip_i2osp hc⟩

variable {L n e y} in
theorem Good.update_reg {v : View} {T : Table L} {t : Nat} (hG : Good L n e y v T t) {d : Nat}
    (hd : d ∉ constRegs) (hd' : d ≠ rTries) (x : Val) :
    Good L n e y (Function.update v.1 d x, v.2) T t where
  consts := (consts_update hd x).2 hG.consts
  tries := by simpa [Function.update_of_ne hd'.symm] using hG.tries
  tab0 := hG.tab0
  tab1 := hG.tab1
  small := hG.small

theorem leValue_replicate_zero : ∀ k : Nat, Spec.Endian.leValue (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, Spec.Endian.leValue, leValue_replicate_zero k]; rfl

theorem os2ip_replicate_zero (k : Nat) : os2ip (List.replicate k 0) = 0 := by
  unfold os2ip Spec.Endian.beValue
  rw [List.reverse_replicate, leValue_replicate_zero]

theorem i2osp_zero (k : Nat) : (i2osp 0 k).getD [] = List.replicate k 0 := by
  rw [(i2osp_eq_some_iff 0 k _).2 ⟨List.length_replicate, os2ip_replicate_zero k⟩]
  rfl


def startL (n e y : Nat) : View := ((start n e y).regs, fun _ => [])

theorem view_start : view (start n e y) = toMap (startL n e y) := rfl

theorem loopR_double (k a : Nat) (f : Nat → Val) (g : Nat → List (List UInt8 × List UInt8))
    (h1 : f 11 = .num 1) (h2 : f 120 = .num 2) (h3 : f 126 = .num a) :
    loopR 11 (fun x => pure (Function.update x.1 126 (Val.num ((x.1 126).toNat * (x.1 120).toNat)),
      x.2)) k (f, g) =
      pure (Function.update f 126 (.num (a * 2 ^ k)), g) := by
  induction k generalizing a f with
  | zero =>
    rw [loopR_zero, pow_zero, Nat.mul_one, ← h3, Function.update_eq_self]
  | succ k ih =>
    rw [loopR_succ, if_pos (by simp [h1])]
    simp only [pure_bind, h2, h3, toNat_num]
    rw [ih (a * 2) (Function.update f 126 (.num (a * 2)))
      (by simp [Function.update_apply, h1]) (by simp [Function.update_apply, h2]) (by simp),
      Function.update_idem, pow_succ, Nat.mul_assoc, Nat.mul_comm 2]

theorem setup_spec (t : Nat) :
    ∃ v₁, execR (setup L t) (startL n e y) = pure v₁ ∧ Consts L n e y v₁.1 ∧
      v₁.1 rTries = .num t ∧ v₁.2 = fun _ => [] := by
  refine ⟨_, by
    simp only [setup, startL, start]
    mach_simp
    rw [loopR_double (a := 1)]
    · mach_simp; rfl
    all_goals simp, ?_, by simp, rfl⟩
  constructor <;> simp only [emLen, maskLen, mgfBlocks, modulusLength, Spec.ceilDiv,
    Nat.sub_sub] <;> simp [i2osp_zero]

end RsaPss.Proofs.Mach
