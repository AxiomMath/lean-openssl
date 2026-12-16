module

import all RsaPss.Proofs.Euf.Lists
import all RsaPss.Proofs.IdSpec
import all RsaPss.Proofs.Natural
import all RsaPss.Proofs.Reduction
import RsaPss.Signer
import all RsaVerify
import all RsaVerifyTheorems
import all IntegerEncoding
import all Endian
import all CeilDiv
import all Block
import IntegerEncodingTheorems
import CeilDivTheorems
import EndianTheorems
import all RsaPss.Proofs.SignVerify
import Mathlib.Data.List.GetD

open OracleSpec OracleComp
open Spec.Notation Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Euf.Program

open Reduction

variable {L n : ℕ}

def unused (n : ℕ) : ℕ := 8 * emLen n - (bits n - 1)

def pEM (n y : ℕ) : List UInt8 := (I2OSP(y, emLen n)).getD []

def pDB (L n : ℕ) (salt : List UInt8) : List UInt8 :=
  List.replicate (emLen n - 2 * L - 2) (0 : UInt8) ++ [0x01] ++ salt

def pFree (L n : ℕ) (u : List UInt8) : List UInt8 :=
  topBits (unused n) (u.headD 0) :: List.replicate (maskLen L n - 1) 0 ++ u.drop (maskLen L n)

def pMask (L n y : ℕ) (salt u : List UInt8) : List UInt8 :=
  List.zipWith (· ^^^ ·)
    (List.zipWith (· ^^^ ·) (pDB L n salt) ((pEM n y).take (maskLen L n)) ++
      List.replicate (mgfBlocks L n * L - maskLen L n) 0) (pFree L n u)

def pH (L n y : ℕ) : Vector UInt8 L := Vector.ofFn fun i => (pEM n y).getD (maskLen L n + i) 0

def pBlock (L n y : ℕ) (salt u : List UInt8) (c : ℕ) : Vector UInt8 L :=
  Vector.ofFn fun i : Fin L => (pMask L n y salt u).getD (c * L + i) 0

theorem programWith_eq (y : ℕ) (salt u : List UInt8) :
    programWith L n y salt u = (pH L n y, (List.range (mgfBlocks L n)).map fun c =>
      ((pH L n y).toList ++ (I2OSP(c, 4)).getD [], pBlock L n y salt u c)) := rfl

section Arith

variable (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n)
include hL hbits

theorem emLen_eq : emLen n = maskLen L n + L + 1 := by
  unfold maskLen emLen Spec.ceilDiv; omega

theorem maskLen_ge : L + 1 ≤ maskLen L n := by
  unfold maskLen emLen Spec.ceilDiv; omega

theorem unused_lt : unused n < 8 := by
  unfold unused emLen Spec.ceilDiv; omega

theorem emBits_eq : bits n - 1 = 8 * emLen n - unused n := by
  unfold unused emLen Spec.ceilDiv; omega

omit hbits in
theorem maskLen_le_blocks : maskLen L n ≤ mgfBlocks L n * L := by
  have := Spec.le_ceilDiv_mul (maskLen L n) L hL
  exact this

omit hbits in
theorem blocks_lt : mgfBlocks L n * L < maskLen L n + L := by
  show ⌈maskLen L n / L⌉ * L < _
  unfold Spec.ceilDiv
  have := Nat.div_mul_le_self (maskLen L n + L - 1) L
  omega

omit hbits in
theorem blocks_le : mgfBlocks L n ≤ maskLen L n :=
  (Spec.ceilDiv_le_iff hL).2 (Nat.le_mul_of_pos_right _ hL)

end Arith

theorem os2ip_append_single (l : List UInt8) (b : UInt8) :
    os2ip (l ++ [b]) = 256 * os2ip l + b.toNat := by
  simp only [os2ip, Spec.Endian.beValue, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, Spec.Endian.leValue]
  simp only [UInt8.size]
  ring

theorem validRep_iff {y : ℕ} : validRep n y = true ↔ y < 2 ^ (bits n - 1) ∧ y % 256 = 0xbc := by
  simp [validRep]

section Valid

variable (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) {y : ℕ}
  (hy : validRep n y = true)
include hL hbits hy

theorem i2osp_eq_pEM : I2OSP(y, emLen n) = some (pEM n y) := by
  obtain ⟨hy1, -⟩ := validRep_iff.1 hy
  have h1 : y < 256 ^ emLen n := by
    have := emBits_eq hL hbits
    have hle : 2 ^ (bits n - 1) ≤ 2 ^ (8 * emLen n) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← Nat.pow_mul]
    omega
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 (i2osp_isSome_of_lt h1)
  simp [pEM, hX]

theorem length_pEM : (pEM n y).length = emLen n :=
  length_i2osp (i2osp_eq_pEM hL hbits hy)

theorem os2ip_pEM : os2ip (pEM n y) = y :=
  os2ip_i2osp (i2osp_eq_pEM hL hbits hy)

theorem pEM_last : (pEM n y).getD (emLen n - 1) 0 = 0xbc := by
  have hl := length_pEM hL hbits hy
  have ho := os2ip_pEM hL hbits hy
  obtain ⟨-, hy2⟩ := validRep_iff.1 hy
  have hne : pEM n y ≠ [] := by
    intro h; rw [h] at hl; have := emLen_eq hL hbits (n := n); simp at hl; omega
  have hl0 := hl
  rw [← List.dropLast_append_getLast hne] at ho hl ⊢
  rw [os2ip_append_single] at ho
  simp only [List.length_append, List.length_singleton] at hl
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
  simp only [show emLen n - 1 - (pEM n y).dropLast.length = 0 by omega,
    List.getElem_singleton]
  apply UInt8.toNat_inj.mp
  have := (pEM n y).getLast hne |>.toNat_lt
  simp only [UInt8.toNat_ofNat]
  omega

theorem pEM_head : ((pEM n y).getD 0 0).toNat < 2 ^ (8 - unused n) := by
  have hl := length_pEM hL hbits hy
  have ho := os2ip_pEM hL hbits hy
  obtain ⟨hy1, -⟩ := validRep_iff.1 hy
  have hE := emLen_eq hL hbits (n := n)
  have hu := unused_lt hL hbits (n := n)
  have hb := emBits_eq hL hbits (n := n)
  obtain ⟨b, rest, hbr⟩ : ∃ b rest, pEM n y = b :: rest := by
    cases h : pEM n y with
    | nil => rw [h] at hl; simp at hl; omega
    | cons b rest => exact ⟨b, rest, rfl⟩
  rw [hbr] at ho hl ⊢
  rw [os2ip_cons] at ho
  simp only [List.length_cons] at hl
  simp only [List.getD_cons_zero]
  have hP : (256 : ℕ) ^ rest.length = 2 ^ (8 * rest.length) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← Nat.pow_mul]
  have h2 : 2 ^ (bits n - 1) = 2 ^ (8 - unused n) * 2 ^ (8 * rest.length) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hP] at ho
  have : b.toNat * 2 ^ (8 * rest.length) < 2 ^ (8 - unused n) * 2 ^ (8 * rest.length) := by
    omega
  exact Nat.lt_of_mul_lt_mul_right this

end Valid

theorem length_pDB (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) {salt : List UInt8}
    (hsalt : salt.length = L) : (pDB L n salt).length = maskLen L n := by
  have := emLen_eq hL hbits (n := n)
  have := maskLen_ge hL hbits (n := n)
  simp [pDB, hsalt]; omega

theorem pFree_getElem? (u : List UInt8) (i : ℕ) (hm : 1 ≤ maskLen L n) :
    (pFree L n u)[i]? = if i = 0 then some (topBits (unused n) (u.headD 0))
      else if i < maskLen L n then some 0 else u[i]? := by
  unfold pFree
  rw [List.getElem?_append]
  simp only [List.length_cons, List.length_replicate, List.getElem?_cons, List.getElem?_replicate,
    List.getElem?_drop]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem pMask_getD (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) {y : ℕ}
    (hy : validRep n y = true) {salt : List UInt8} (hsalt : salt.length = L) (u : List UInt8)
    {i : ℕ} (hi : i < mgfBlocks L n * L) :
    (pMask L n y salt u).getD i 0 =
      if i < maskLen L n then
        (pDB L n salt).getD i 0 ^^^ (pEM n y).getD i 0 ^^^
          (if i = 0 then topBits (unused n) (u.headD 0) else 0)
      else u.getD i 0 := by
  have hD := length_pDB hL hbits hsalt (n := n)
  have hE := length_pEM hL hbits hy
  have hE' := emLen_eq hL hbits (n := n)
  have hm := maskLen_ge hL hbits (n := n)
  have hz : (List.zipWith (· ^^^ ·) (pDB L n salt) ((pEM n y).take (maskLen L n))).length =
      maskLen L n := by simp [hD, hE]; omega
  have hF := pFree_getElem? (L := L) (n := n) u i (by omega)
  unfold pMask
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_append, hz, hF]
  by_cases him : i < maskLen L n
  · simp only [him, ↓reduceIte, List.getElem?_zipWith, List.getElem?_take]
    rw [List.getElem?_eq_getElem (by omega : i < (pDB L n salt).length),
      List.getElem?_eq_getElem (by omega : i < (pEM n y).length)]
    rw [List.getD_eq_getElem _ _ (by omega : i < (pDB L n salt).length),
      List.getD_eq_getElem _ _ (by omega : i < (pEM n y).length)]
    by_cases hi0 : i = 0 <;> simp [hi0]
  · simp only [him, ↓reduceIte, List.getElem?_replicate,
      show i - maskLen L n < mgfBlocks L n * L - maskLen L n by omega,
      show i ≠ 0 by omega, List.getD_eq_getElem?_getD]
    cases u[i]? <;> simp

theorem ext_getD {l₁ l₂ : List UInt8} (hl : l₁.length = l₂.length)
    (h : ∀ i < l₁.length, l₁.getD i 0 = l₂.getD i 0) : l₁ = l₂ := by
  apply List.ext_getElem hl
  intro i h₁ h₂
  have := h i h₁
  rwa [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at this

private theorem getD_clearLeftmostBits (k : ℕ) (l : List UInt8) (i : ℕ) :
    (Spec.RsaVerify.clearLeftmostBits k l).getD i 0 =
      if i = 0 then (if l = [] then 0 else UInt8.ofNat ((l.getD 0 0).toNat % 2 ^ (8 - k)))
      else l.getD i 0 := by
  cases l with
  | nil => simp [Spec.RsaVerify.clearLeftmostBits]
  | cons b rest =>
    cases i <;> simp [Spec.RsaVerify.clearLeftmostBits]

private theorem length_clearLeftmostBits (k : ℕ) (l : List UInt8) :
    (Spec.RsaVerify.clearLeftmostBits k l).length = l.length := by
  cases l <;> rfl

theorem topBits_toNat (k : ℕ) (b : UInt8) :
    (topBits k b).toNat = b.toNat / 2 ^ (8 - k) * 2 ^ (8 - k) := by
  unfold topBits
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt]
  have := Nat.div_mul_le_self b.toNat (2 ^ (8 - k))
  have := b.toNat_lt
  exact lt_of_le_of_lt (by assumption) (by simpa using this)

theorem topBits_mod (k : ℕ) (b : UInt8) : (topBits k b).toNat % 2 ^ (8 - k) = 0 := by
  rw [topBits_toNat, Nat.mul_mod_left]

theorem clear_xor_top {k : ℕ} {a t : UInt8} (ha : a.toNat < 2 ^ (8 - k))
    (ht : t.toNat % 2 ^ (8 - k) = 0) : UInt8.ofNat ((a ^^^ t).toNat % 2 ^ (8 - k)) = a := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_xor, Nat.xor_mod_two_pow, ht, Nat.xor_zero, Nat.mod_eq_of_lt ha]
  simp only [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt a.toNat_lt

theorem getD_zipWith {f : UInt8 → UInt8 → UInt8} {a b : List UInt8} {i : ℕ}
    (ha : i < a.length) (hb : i < b.length) :
    (List.zipWith f a b).getD i 0 = f (a.getD i 0) (b.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ ha,
    List.getD_eq_getElem _ _ hb, List.getElem_zipWith]

theorem getD_map_range {α : Type} {d : α} {k i : ℕ} (g : ℕ → α) (hi : i < k) :
    ((List.range k).map g).getD i d = g i := by
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp


theorem ofFn_eq_map_range {α : Type} (k : ℕ) (g : ℕ → α) :
    List.ofFn (fun i : Fin k => g i.val) = (List.range k).map g := by
  apply List.ext_getElem <;> simp

theorem getD_ofFn {α : Type} {d : α} {k i : ℕ} (g : ℕ → α) (hi : i < k) :
    (List.ofFn fun j : Fin k => g j.val).getD i d = g i := by
  rw [ofFn_eq_map_range, getD_map_range _ hi]

theorem flatten_blocks {α : Type} (L : ℕ) (g : ℕ → α) (B : ℕ) :
    ((List.range B).map fun c => List.ofFn fun i : Fin L => g (c * L + i)).flatten =
      (List.range (B * L)).map g := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul, List.range_add,
      List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [ofFn_eq_map_range L (fun i => g (B * L + i))]
    rfl

theorem mgf1_slices (hL : 0 < L) (f : List UInt8 → Vector UInt8 L) (s l : List UInt8) {len : ℕ}
    (hlen : len ≤ 2 ^ 32 * L)
    (hf : ∀ c < ⌈len / L⌉, f (s ++ (I2OSP(c, 4)).getD []) =
      Vector.ofFn fun i : Fin L => l.getD (c * L + i) 0) :
    mgf1 (hashFn hL f) s len = some ((List.range len).map fun i => l.getD i 0) := by
  have hB : ⌈len / L⌉ ≤ 2 ^ 32 := (Spec.ceilDiv_le_iff hL).2 (by rw [Nat.mul_comm]; omega)
  have hmap : ∀ k ≤ ⌈len / L⌉, (List.range k).mapM (fun counter => do
      let C ← I2OSP(counter, 4)
      pure ((hashFn hL f).hash (s ‖ C)).toList) =
        some ((List.range k).map fun c => List.ofFn fun i : Fin L => l.getD (c * L + i) 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk4 : k < 256 ^ 4 := by have : (256 : ℕ) ^ 4 = 2 ^ 32 := by norm_num
                                   omega
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 (i2osp_isSome_of_lt hk4)
      have hfk := hf k (by omega)
      rw [hC] at hfk
      rw [List.range_succ, List.mapM_append, ih (by omega)]
      simp only [List.mapM_cons, List.mapM_nil, hC, List.map_append, List.map_cons, List.map_nil]
      simp only [hashFn, Option.getD_some] at hfk ⊢
      simp [Option.pure_def, Option.bind_eq_bind, hfk, Vector.toList_ofFn]
  unfold mgf1
  simp only [hashFn] at hmap ⊢
  simp only [show ¬ 2 ^ 32 * L < len by omega, ↓reduceIte]
  rw [hmap _ le_rfl]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  rw [flatten_blocks L (fun i => l.getD i 0), ← List.map_take, List.take_range]
  congr 2
  have := Spec.le_ceilDiv_mul len L hL
  omega

theorem blocks_of_agree {f : List UInt8 → Vector UInt8 L} {y : ℕ} {salt u : List UInt8}
    (hblocks : ∀ b ∈ (programWith L n y salt u).2, f b.1 = b.2) :
    ∀ c < mgfBlocks L n, f ((pH L n y).toList ++ (I2OSP(c, 4)).getD []) =
      Vector.ofFn fun i : Fin L => (pMask L n y salt u).getD (c * L + i) 0 := by
  intro c hc
  rw [programWith_eq] at hblocks
  exact hblocks _ (List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩)

section Programmed

variable (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) (hsize : bits n ≤ 16384) {y : ℕ}
  (hy : validRep n y = true) {salt : List UInt8} (hsalt : salt.length = L) {u : List UInt8}
  {f : List UInt8 → Vector UInt8 L} (hblocks : ∀ b ∈ (programWith L n y salt u).2, f b.1 = b.2)
include hL hbits hsize hy hsalt hblocks

omit hy in
theorem mgf1_programmed :
    mgf1 (hashFn hL f) (pH L n y).toList (maskLen L n) =
      some ((List.range (maskLen L n)).map fun i => (pMask L n y salt u).getD i 0) := by
  refine mgf1_slices hL f _ _ ?_ (blocks_of_agree hblocks)
  have := emLen_eq hL hbits (n := n)
  have : emLen n ≤ 2048 := by unfold emLen Spec.ceilDiv; omega
  have : 1 * 2 ^ 32 ≤ L * 2 ^ 32 := Nat.mul_le_mul_right _ hL
  omega

omit hsize hblocks in
theorem getD_xor_mask {i : ℕ} (hi : i < maskLen L n) :
    ((pDB L n salt).getD i 0 ^^^ (pMask L n y salt u).getD i 0) =
      (pEM n y).getD i 0 ^^^ (if i = 0 then topBits (unused n) (u.headD 0) else 0) := by
  have := maskLen_le_blocks hL (n := n)
  rw [pMask_getD hL hbits hy hsalt u (by omega)]
  simp only [hi, ↓reduceIte]
  generalize (pDB L n salt).getD i 0 = a
  generalize (pEM n y).getD i 0 = b
  generalize (if i = 0 then topBits (unused n) (u.headD 0) else 0) = c
  rw [← UInt8.xor_assoc, ← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]

omit hsize hblocks in
private theorem em_programmed :
    Spec.RsaVerify.clearLeftmostBits (unused n) (List.zipWith (· ^^^ ·) (pDB L n salt)
        ((List.range (maskLen L n)).map fun i => (pMask L n y salt u).getD i 0)) ++
      (pH L n y).toList ++ [188] = pEM n y := by
  have hE := emLen_eq hL hbits (n := n)
  have hm := maskLen_ge hL hbits (n := n)
  have hl := length_pEM hL hbits hy
  have hD := length_pDB hL hbits hsalt (n := n)
  have hlast := pEM_last hL hbits hy
  have hhead := pEM_head hL hbits hy
  have hZ : (List.zipWith (· ^^^ ·) (pDB L n salt)
      ((List.range (maskLen L n)).map fun i => (pMask L n y salt u).getD i 0)).length =
      maskLen L n := by simp [hD]
  apply ext_getD (by simp [length_clearLeftmostBits, hl]; omega)
  intro i hi
  simp only [List.length_append, length_clearLeftmostBits, hZ, Vector.length_toList,
    List.length_singleton] at hi
  by_cases him : i < maskLen L n
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by rw [length_clearLeftmostBits, hZ]; exact him),
      getD_clearLeftmostBits]
    have hx : ∀ j < maskLen L n, (List.zipWith (· ^^^ ·) (pDB L n salt)
        ((List.range (maskLen L n)).map fun i => (pMask L n y salt u).getD i 0)).getD j 0 =
          (pEM n y).getD j 0 ^^^ (if j = 0 then topBits (unused n) (u.headD 0) else 0) := by
      intro j hj
      rw [getD_zipWith (by omega) (by simp; omega), getD_map_range _ hj]
      exact getD_xor_mask hL hbits hy hsalt hj
    by_cases hi0 : i = 0
    · subst hi0
      have hne : List.zipWith (· ^^^ ·) (pDB L n salt)
          ((List.range (maskLen L n)).map fun i => (pMask L n y salt u).getD i 0) ≠ [] := by
        intro h; rw [h] at hZ; simp at hZ; omega
      simp only [↓reduceIte, hne, hx 0 him]
      exact clear_xor_top hhead (topBits_mod _ _)
    · simp only [hi0, ↓reduceIte, hx i him, UInt8.xor_zero]
  · rw [List.append_assoc,
      List.getD_append_right _ _ _ _ (by rw [length_clearLeftmostBits, hZ]; omega),
      length_clearLeftmostBits, hZ]
    by_cases hiL : i < maskLen L n + L
    · rw [List.getD_append _ _ _ _ (by simp; omega)]
      simp only [pH, Vector.toList_ofFn]
      rw [getD_ofFn (fun j => (pEM n y).getD (maskLen L n + j) 0) (by omega)]
      congr 1; omega
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [Vector.length_toList]
      rw [show i - maskLen L n - L = 0 by omega, show i = emLen n - 1 by omega, hlast]
      rfl

theorem encode_eq (M : List UInt8)
    (hh : f (List.replicate 8 0 ++ (f M).toList ++ salt) = pH L n y) :
    emsaPssEncode (hashFn hL f) M (bits n - 1) salt = some (pEM n y) := by
  have hE := emLen_eq hL hbits (n := n)
  have hm := maskLen_ge hL hbits (n := n)
  have hEm : ⌈(bits n - 1) / 8⌉ = emLen n := rfl
  obtain ⟨EM, hEM⟩ := emsaPssEncode_isSome (hashFn hL f) M salt (emBits := bits n - 1)
    (by simp only [hashFn]; omega)
    (by rw [hEm]; have : emLen n ≤ 2048 := (by unfold emLen Spec.ceilDiv; omega); omega)
  rw [hEM]
  congr 1
  unfold emsaPssEncode at hEM
  dsimp only at hEM
  split at hEM
  · cases hEM
  split at hEM
  · cases hEM
  rename_i dbMask hmgf
  simp only [Option.some.injEq] at hEM
  subst hEM
  have key : ((hashFn hL f).hash (List.replicate 8 0 ++ ((hashFn hL f).hash M).toList ++ salt)).toList
      = (pH L n y).toList := congrArg Vector.toList hh
  simp only [Spec.Block.xorBytes]
  rw [key] at hmgf ⊢
  have hmgf' : mgf1 (hashFn hL f) (pH L n y).toList (maskLen L n) = some dbMask := hmgf
  rw [mgf1_programmed hL hbits hsize hsalt hblocks] at hmgf'
  cases hmgf'
  have hfL : (hashFn hL f).L = L := rfl
  simp only [hfL, hEm]
  have hDB : List.replicate (emLen n - salt.length - L - 2) (0 : UInt8) ++ [1] ++ salt =
      pDB L n salt := by
    rw [hsalt, show emLen n - L - L - 2 = emLen n - 2 * L - 2 by omega]; rfl
  rw [hDB]
  exact em_programmed hL hbits hy hsalt

end Programmed

theorem correct_encode (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n)
    (hsize : bits n ≤ 16384) {y : ℕ} (hy : validRep n y = true) {salt : List UInt8}
    (hsalt : salt.length = L) (u : List UInt8) (f : List UInt8 → Vector UInt8 L) (M : List UInt8)
    (hh : f (List.replicate 8 0 ++ (f M).toList ++ salt) = (programWith L n y salt u).1)
    (hblocks : ∀ b ∈ (programWith L n y salt u).2, f b.1 = b.2) :
    emsaPssEncodeWith (m := Id) f salt M (bits n - 1) = some ((I2OSP(y, emLen n)).getD []) := by
  rw [emsaPssEncodeWith_id hL f]
  exact encode_eq hL hbits hsize hy hsalt hblocks M hh

theorem correct (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n)
    (hsize : bits n ≤ 16384) {y : ℕ} (hy : validRep n y = true) {salt : List UInt8}
    (hsalt : salt.length = L) (u : List UInt8) (f : List UInt8 → Vector UInt8 L) (M : List UInt8)
    (hh : f (List.replicate 8 0 ++ (f M).toList ++ salt) = (programWith L n y salt u).1)
    (hblocks : ∀ b ∈ (programWith L n y salt u).2, f b.1 = b.2) :
    emsaPssVerifyWith (m := Id) f M ((I2OSP(y, emLen n)).getD []) (bits n - 1) L = true := by
  rw [emsaPssVerifyWith_id hL f]
  have := emsaPssVerify_emsaPssEncode _ _ _ _ _ (encode_eq hL hbits hsize hy hsalt hblocks M hh)
  rwa [hsalt] at this

theorem bits_le_of_publicKeyOk {e : ℕ} (hok : publicKeyOk n e = true) : bits n ≤ 16384 := by
  simp only [publicKeyOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1.2

theorem odd_of_publicKeyOk {e : ℕ} (hok : publicKeyOk n e = true) : n % 2 = 1 := by
  simp only [publicKeyOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact hok.1.1.1

theorem correct_pss (hL : 0 < L) {e : ℕ} (hbits : 8 * (2 * L + 2) - 6 ≤ bits n)
    (hok : publicKeyOk n e = true) {x y : ℕ} (hx : x < n) (hxy : Nat.powMod x e n = y)
    (hy : validRep n y = true) {salt : List UInt8} (hsalt : salt.length = L) (u : List UInt8)
    (f : List UInt8 → Vector UInt8 L) (M : List UInt8)
    (hh : f (List.replicate 8 0 ++ (f M).toList ++ salt) = (programWith L n y salt u).1)
    (hblocks : ∀ b ∈ (programWith L n y salt u).2, f b.1 = b.2) :
    pssVerifyWith (m := Id) f n e M ((I2OSP(x, modulusLength n)).getD []) L = true := by
  have hsize := bits_le_of_publicKeyOk hok
  have hn : 0 < n := by omega
  have hk : n < 256 ^ modulusLength n := by
    have := (bits_le_iff n (8 * modulusLength n)).1 (by unfold modulusLength Spec.ceilDiv; omega)
    rwa [Nat.pow_mul] at this
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 (i2osp_isSome_of_lt (lt_trans hx hk))
  have hv := correct hL hbits hsize hy hsalt u f M hh hblocks
  rw [emsaPssVerifyWith_id hL f] at hv
  rw [hS, Option.getD_some, pssVerifyWith_id hL f]
  have hr : rsavp1 n e (os2ip S) = some y := by
    rw [os2ip_i2osp hS]
    simp only [rsavp1, hok, hx, decide_true, Bool.and_self, ↓reduceIte, hxy]
  have hI : I2OSP(y, ⌈(bits n - 1) / 8⌉) = some (pEM n y) := i2osp_eq_pEM hL hbits hy
  simp only [pssVerify, length_i2osp hS, Nat.lt_irrefl, ↓reduceIte, hr, hI]
  exact hv

section Transfer

variable {m : Type → Type} [Monad m] [LawfulMonad m]

private theorem pure_run_bind {α β : Type} (x : Id α) (g : α → Id β) :
    (pure (Id.run (x >>= g)) : m β) = (pure (Id.run x) : m α) >>= fun a => pure (Id.run (g a)) := by
  rw [pure_bind]; rfl

theorem emsaPssVerifyWith_pure (f : List UInt8 → Vector UInt8 L) (M EM : List UInt8)
    (emBits sLen : ℕ) :
    emsaPssVerifyWith (m := m) (fun X => pure (f X)) M EM emBits sLen =
      pure (emsaPssVerifyWith (m := Id) f M EM emBits sLen) :=
  (emsaPssVerifyWith_natural (m := Id) (n := m) (fun x => pure (Id.run x)) (fun _ => rfl)
    pure_run_bind f M EM emBits sLen).symm

theorem pssVerifyWith_pure (f : List UInt8 → Vector UInt8 L) (k e : ℕ) (M S : List UInt8)
    (sLen : ℕ) :
    pssVerifyWith (m := m) (fun X => pure (f X)) k e M S sLen =
      pure (pssVerifyWith (m := Id) f k e M S sLen) :=
  (pssVerifyWith_natural (m := Id) (n := m) (fun x => pure (Id.run x)) (fun _ => rfl)
    pure_run_bind f k e M S sLen).symm

theorem emsaPssEncodeWith_pure (f : List UInt8 → Vector UInt8 L) (salt M : List UInt8)
    (emBits : ℕ) :
    emsaPssEncodeWith (m := m) (fun X => pure (f X)) salt M emBits =
      pure (emsaPssEncodeWith (m := Id) f salt M emBits) :=
  (emsaPssEncodeWith_natural (m := Id) (n := m) (fun x => pure (Id.run x)) (fun _ => rfl)
    pure_run_bind f salt M emBits).symm

end Transfer

private theorem nat_xor_cancel {x b c : ℕ} (h : x ^^^ (b ^^^ c) = b) : x = c := by
  have : x = (x ^^^ (b ^^^ c)) ^^^ (b ^^^ c) := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [this, h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem toNat_ofNat_mod (v k : ℕ) (hk : k ≤ 8) : (UInt8.ofNat (v % 2 ^ k)).toNat = v % 2 ^ k := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt]
  have := Nat.mod_lt v (Nat.two_pow_pos k)
  have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk
  exact lt_of_lt_of_le (by assumption) (by simpa using this)

theorem pDB_head_lt (salt : List UInt8) : ((pDB L n salt).getD 0 0).toNat < 2 := by
  unfold pDB
  generalize emLen n - 2 * L - 2 = k
  cases k with
  | zero => simp
  | succ k => simp [List.replicate_succ]

theorem unique (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) (hsize : bits n ≤ 16384)
    (f : List UInt8 → Vector UInt8 L) (M EM : List UInt8)
    (hacc : emsaPssVerifyWith (m := Id) f M EM (bits n - 1) L = true) :
    ∃ salt : List UInt8, salt.length = L ∧
      (f (List.replicate 8 0 ++ (f M).toList ++ salt)).toList = (EM.drop (maskLen L n)).take L ∧
      ∀ (y : ℕ) (u : List UInt8), validRep n y = true →
        (programWith L n y salt u).1.toList = (EM.drop (maskLen L n)).take L →
        (∀ b ∈ (programWith L n y salt u).2, f b.1 = b.2) →
        EM = (I2OSP(y, emLen n)).getD [] := by
  have hE := emLen_eq hL hbits (n := n)
  have hm := maskLen_ge hL hbits (n := n)
  have hu8 := unused_lt hL hbits (n := n)
  have hEm : ⌈(bits n - 1) / 8⌉ = emLen n := rfl
  have hun : 8 * emLen n - (bits n - 1) = unused n := rfl
  have hsub : emLen n - L - 1 = maskLen L n := rfl
  have hfL : (hashFn hL f).L = L := rfl
  rw [emsaPssVerifyWith_id hL f] at hacc
  unfold emsaPssVerify at hacc
  simp only [hfL, hEm, hun, hsub] at hacc
  split at hacc
  · cases hacc
  rename_i hlen
  split at hacc
  · cases hacc
  split at hacc
  · cases hacc
  rename_i hlast
  split at hacc
  · cases hacc
  rename_i hclr
  split at hacc
  · cases hacc
  rename_i dbMask hmgf
  split at hacc
  · cases hacc
  rename_i hdb
  simp only [ne_eq, Decidable.not_not] at hlen
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlast hclr
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hdb
  have hdbl : dbMask.length = maskLen L n := length_of_mgf1 hmgf
  generalize hDB' : Spec.RsaVerify.clearLeftmostBits (unused n)
    (List.zipWith (· ^^^ ·) (List.take (maskLen L n) EM) dbMask) = DB' at hdb hacc
  have hDBl : DB'.length = maskLen L n := by
    rw [← hDB', length_clearLeftmostBits]; simp [hdbl, hlen]; omega
  have hps : emLen n - L - L - 2 = maskLen L n - L - 1 := by omega
  rw [hps] at hdb
  rw [hDBl] at hacc
  refine ⟨DB'.drop (maskLen L n - L), by simp [hDBl]; omega, (beq_iff_eq.1 hacc).symm, ?_⟩
  intro y u hy hH hblocks
  have hmp := mgf1_programmed hL hbits hsize (y := y) (u := u)
    (salt := DB'.drop (maskLen L n - L)) (by simp [hDBl]; omega) hblocks
  have hHt : (pH L n y).toList = List.take L (List.drop (maskLen L n) EM) := hH
  rw [hHt, hmgf] at hmp
  cases hmp
  set salt := DB'.drop (maskLen L n - L) with hsalt_def
  have hsalt : salt.length = L := by simp [hsalt_def, hDBl]; omega
  have hl := length_pEM hL hbits hy
  have hDBeq : DB' = pDB L n salt := by
    have hp : maskLen L n - L - 1 < DB'.length := by omega
    rw [← List.take_append_drop (maskLen L n - L - 1) DB', List.drop_eq_getElem_cons hp, hdb.1]
    have h1 : DB'[maskLen L n - L - 1] = 1 := by
      have := hdb.2; rw [List.getElem?_eq_getElem hp] at this; exact Option.some.inj this
    rw [h1, hsalt_def, show maskLen L n - L - 1 + 1 = maskLen L n - L by omega]
    simp only [pDB, show emLen n - 2 * L - 2 = maskLen L n - L - 1 by omega, List.append_assoc,
      List.cons_append, List.nil_append]
  have hZ : ∀ j < maskLen L n, (List.zipWith (· ^^^ ·) (List.take (maskLen L n) EM)
      ((List.range (maskLen L n)).map fun i => (pMask L n y salt u).getD i 0)).getD j 0 =
        EM.getD j 0 ^^^ (pMask L n y salt u).getD j 0 := by
    intro j hj
    rw [getD_zipWith (by simp; omega) (by simp; omega), getD_map_range _ hj,
      List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, ← List.getD_eq_getElem?_getD]
  have hX := fun j (hj : j < maskLen L n) => getD_xor_mask hL hbits hy hsalt (u := u) hj
  show EM = pEM n y
  apply ext_getD (by rw [hlen, hl])
  intro i hi
  rw [hlen] at hi
  by_cases him : i < maskLen L n
  · have hDi := congrArg (fun l => l.getD i 0) hDB'
    simp only [hDBeq, getD_clearLeftmostBits, hZ i him] at hDi
    by_cases hi0 : i = 0
    · subst hi0
      have hne : List.zipWith (· ^^^ ·) (List.take (maskLen L n) EM)
          ((List.range (maskLen L n)).map fun i => (pMask L n y salt u).getD i 0) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hlen] at this; omega
      simp only [↓reduceIte, hne, hZ 0 him] at hDi
      have hk : 2 ≤ 2 ^ (8 - unused n) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ 8 - unused n by omega)
        simpa using this
      have hb := pDB_head_lt (L := L) (n := n) salt
      have hDi' := congrArg UInt8.toNat hDi
      rw [toNat_ofNat_mod _ _ (by omega)] at hDi'
      have hc0 := congrArg (fun l => l.getD 0 0) hclr
      have hne' : List.take (maskLen L n) EM ≠ [] := by
        intro h; have := congrArg List.length h; simp [hlen] at this; omega
      simp only [getD_clearLeftmostBits, ↓reduceIte, hne'] at hc0
      have hc0' := congrArg UInt8.toNat hc0
      rw [toNat_ofNat_mod _ _ (by omega)] at hc0'
      have hEM0 : (List.take (maskLen L n) EM).getD 0 0 = EM.getD 0 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
          ← List.getD_eq_getElem?_getD]
      rw [hEM0] at hc0'
      have hmask0 : (pMask L n y salt u).getD 0 0 =
          (pDB L n salt).getD 0 0 ^^^ ((pEM n y).getD 0 0 ^^^ topBits (unused n) (u.headD 0)) := by
        have := hX 0 (by omega)
        simp only [↓reduceIte] at this
        rw [← this, ← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]
      rw [hmask0, UInt8.toNat_xor, UInt8.toNat_xor, UInt8.toNat_xor, Nat.xor_mod_two_pow,
        Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, topBits_mod, Nat.xor_zero, hc0',
        Nat.mod_eq_of_lt (lt_of_lt_of_le hb hk),
        Nat.mod_eq_of_lt (pEM_head hL hbits hy)] at hDi'
      exact UInt8.toNat_inj.mp (nat_xor_cancel hDi')
    · simp only [hi0, ↓reduceIte] at hDi
      have := hX i him
      simp only [hi0, ↓reduceIte, UInt8.xor_zero] at this
      rw [← this, ← hDi, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]
  · by_cases hiL : i < maskLen L n + L
    · have h1 : EM.getD i 0 = (List.take L (List.drop (maskLen L n) EM)).getD (i - maskLen L n) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
          ite_eq_left (by omega), List.getElem?_drop]
        congr 2; omega
      rw [h1, ← hHt]
      simp only [pH, Vector.toList_ofFn]
      rw [getD_ofFn (fun j => (pEM n y).getD (maskLen L n + j) 0) (by omega)]
      congr 1; omega
    · rw [show i = emLen n - 1 by omega, pEM_last hL hbits hy]
      rw [List.getLast?_eq_getElem?, hlen] at hlast
      rw [List.getD_eq_getElem?_getD, hlast]
      rfl

section Uniform

theorem card_uint8 : Fintype.card UInt8 = 256 := by
  rw [← FinEnum.card_eq_fintypeCard]; rfl

theorem card_vector (k : ℕ) : Fintype.card (Vector UInt8 k) = 256 ^ k := by
  rw [Fintype.card_congr (arrayVectorEquivFin UInt8 k), Fintype.card_fun, card_uint8,
    Fintype.card_fin]

theorem map_uniform_of_bijective {α β : Type} [SampleableType α] [SampleableType β] {F : α → β}
    (hF : Function.Bijective F) : (F <$> ($ᵗ α : ProbComp α)) =ᵈ ($ᵗ β : ProbComp β) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [evalDist_map_of_discrete, SampleableType.evalDist_uniformSample,
    SampleableType.evalDist_uniformSample]
  exact ProbabilityTheory.map_uniformOn_univ_of_bijective Measurable.of_discrete hF

theorem map_fst_uniform {α β γ : Type} [SampleableType α] [SampleableType β] [SampleableType γ]
    [Fintype α] [Fintype β] [Fintype γ] (F : α → β × γ) (hinj : Function.Injective F)
    (hcard : Fintype.card α = Fintype.card β * Fintype.card γ) :
    ((fun a => (F a).1) <$> ($ᵗ α : ProbComp α)) =ᵈ ($ᵗ β : ProbComp β) := by
  have hbij : Function.Bijective F := (Fintype.bijective_iff_injective_and_card F).2
    ⟨hinj, by rw [Fintype.card_prod]; exact hcard⟩
  have h2 : ((fun a => (F a).1) <$> ($ᵗ α : ProbComp α)) = Prod.fst <$> (F <$> ($ᵗ α : ProbComp α)) := by
    rw [Functor.map_map]
  rw [h2]
  refine (EvalDistEq.map (map_uniform_of_bijective hbij) Prod.fst).trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [map_bind, map_pure]
  refine (EvalDistEq.bind_right _ fun b => EvalDistEq.bind_const _ (pure b)).trans ?_
  rw [bind_pure]

theorem sampleBlocks_eq_ofFn (B : ℕ) :
    sampleBlocks L B =ᵈ
      ((fun g => List.ofFn g) <$> ($ᵗ (Fin B → Vector UInt8 L) : ProbComp _)) := by
  induction B with
  | zero =>
    simp only [sampleBlocks_zero, List.ofFn_zero]
    exact (EvalDistEq.map_const _ _).symm
  | succ B ih =>
    have hcons : Function.Bijective (fun p : Vector UInt8 L × (Fin B → Vector UInt8 L) =>
        (Fin.cons p.1 p.2 : Fin (B + 1) → Vector UInt8 L)) :=
      (Fin.consEquiv fun _ : Fin (B + 1) => Vector UInt8 L).bijective
    refine EvalDistEq.trans ?_ (EvalDistEq.map (map_uniform_of_bijective hcons) _)
    rw [Functor.map_map, SampleableType.uniformSample_prod_eq_bind, sampleBlocks_succ]
    simp only [map_bind, map_pure, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    refine EvalDistEq.bind_right _ fun v => ?_
    refine (EvalDistEq.bind_left ih _).trans ?_
    rw [map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp_apply, pure_bind]
    exact EvalDistEq.refl _

end Uniform

theorem blockEntriesFrom_eq (h : Vector UInt8 L) :
    ∀ (k : ℕ) (l : List (Vector UInt8 L)), blockEntriesFrom h k l =
      (List.range l.length).map fun c => (blockPt h (k + c), l.getD c (Vector.replicate L 0))
  | _, [] => rfl
  | k, b :: l => by
    rw [blockEntriesFrom, blockEntriesFrom_eq h (k + 1) l, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.getD_cons_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply, List.getD_cons_succ]
    congr 2; omega

theorem headD_eq_getD (l : List UInt8) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl

private theorem xor_cancel_left {a b c : UInt8} (h : a ^^^ b = a ^^^ c) : b = c := by
  have := congrArg (a ^^^ ·) h
  simpa [← UInt8.xor_assoc] using this

def progMap (L n : ℕ) (salt : List UInt8) :
    Fin (2 ^ (bits n - 1 - 8)) × Vector UInt8 (mgfBlocks L n * L) →
      (Vector UInt8 L × (Fin (mgfBlocks L n) → Vector UInt8 L)) ×
        (Fin (2 ^ (8 - unused n)) × Vector UInt8 (maskLen L n - 1)) :=
  fun ju => ((pH L n (256 * ju.1.val + 0xbc),
      fun c => pBlock L n (256 * ju.1.val + 0xbc) salt ju.2.toList c.val),
    (⟨(ju.2.toList.headD 0).toNat % 2 ^ (8 - unused n), Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
      Vector.ofFn fun i : Fin (maskLen L n - 1) => ju.2.toList.getD (i.val + 1) 0))

section ProgMap

variable (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) {salt : List UInt8}
  (hsalt : salt.length = L)
include hL hbits

omit hL in
theorem validRep_of_fin (j : Fin (2 ^ (bits n - 1 - 8))) :
    validRep n (256 * j.val + 0xbc) = true := by
  rw [validRep_iff]
  have hj := j.isLt
  have h : 2 ^ (bits n - 1) = 256 * 2 ^ (bits n - 1 - 8) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← Nat.pow_add]; congr 1; omega
  omega

omit hL hbits in
theorem programWith_progMap (j : Fin (2 ^ (bits n - 1 - 8)))
    (u : Vector UInt8 (mgfBlocks L n * L)) :
    programWith L n (256 * j.val + 0xbc) salt u.toList =
      (fun p : Vector UInt8 L × (Fin (mgfBlocks L n) → Vector UInt8 L) =>
        (p.1, blockEntries p.1 (List.ofFn p.2))) (progMap L n salt (j, u)).1 := by
  rw [programWith_eq]
  simp only [progMap, blockEntries, blockEntriesFrom_eq, List.length_ofFn, Nat.zero_add,
    Prod.mk.injEq, true_and]
  refine List.map_congr_left fun c hc => ?_
  rw [List.mem_range] at hc
  rw [getD_ofFn (fun c => pBlock L n (256 * j.val + 0xbc) salt u.toList c) hc]
  rfl

include hsalt in
theorem progMap_injective : Function.Injective (progMap L n salt) := by
  rintro ⟨j, u⟩ ⟨j', u'⟩ hF
  simp only [progMap, Prod.mk.injEq, Fin.mk.injEq] at hF
  obtain ⟨⟨hH, hB⟩, hlow, hmid⟩ := hF
  have hy := validRep_of_fin hbits j
  have hy' := validRep_of_fin hbits j'
  have hE := emLen_eq hL hbits (n := n)
  have hm := maskLen_ge hL hbits (n := n)
  have hmB := maskLen_le_blocks hL (n := n)
  have hl := length_pEM hL hbits hy
  have hl' := length_pEM hL hbits hy'
  have hM : ∀ i < mgfBlocks L n * L, (pMask L n (256 * j.val + 0xbc) salt u.toList).getD i 0 =
      (pMask L n (256 * j'.val + 0xbc) salt u'.toList).getD i 0 := by
    intro i hi
    have hc : i / L < mgfBlocks L n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have h1 := congrArg (fun v : Vector UInt8 L => v[i % L]'(Nat.mod_lt _ hL))
      (congrFun hB ⟨i / L, hc⟩)
    simp only [pBlock, Vector.getElem_ofFn] at h1
    rwa [Nat.div_add_mod'] at h1
  have hM' := fun i (hi : i < mgfBlocks L n * L) => by
    have := hM i hi
    rw [pMask_getD hL hbits hy hsalt _ hi, pMask_getD hL hbits hy' hsalt _ hi] at this
    exact this
  have h0 := hM' 0 (by omega)
  simp only [show 0 < maskLen L n by omega, ↓reduceIte, UInt8.xor_assoc] at h0
  have h0' := xor_cancel_left h0
  have hk := pEM_head hL hbits hy
  have hk' := pEM_head hL hbits hy'
  have hE0 : (pEM n (256 * j.val + 0xbc)).getD 0 0 = (pEM n (256 * j'.val + 0xbc)).getD 0 0 := by
    have := congrArg (fun b : UInt8 => b.toNat % 2 ^ (8 - unused n)) h0'
    simp only [UInt8.toNat_xor, Nat.xor_mod_two_pow, topBits_mod, Nat.xor_zero,
      Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at this
    exact UInt8.toNat_inj.mp this
  have hEM : pEM n (256 * j.val + 0xbc) = pEM n (256 * j'.val + 0xbc) := by
    apply ext_getD (by rw [hl, hl'])
    intro i hi
    rw [hl] at hi
    by_cases him : i < maskLen L n
    · by_cases hi0 : i = 0
      · subst hi0; exact hE0
      · have := hM' i (by omega)
        simp only [him, hi0, ↓reduceIte, UInt8.xor_zero] at this
        exact xor_cancel_left this
    · by_cases hiL : i < maskLen L n + L
      · have := congrArg (fun v : Vector UInt8 L => v[i - maskLen L n]'(by omega)) hH
        simp only [pH, Vector.getElem_ofFn] at this
        rwa [show maskLen L n + (i - maskLen L n) = i by omega] at this
      · rw [show i = emLen n - 1 by omega, pEM_last hL hbits hy, pEM_last hL hbits hy']
  have hyy : 256 * j.val + 0xbc = 256 * j'.val + 0xbc := by
    rw [← os2ip_pEM hL hbits hy, ← os2ip_pEM hL hbits hy', hEM]
  have hj : j = j' := Fin.ext (by omega)
  subst hj
  refine Prod.ext rfl ?_
  apply Vector.toList_inj.mp
  apply ext_getD (by simp)
  intro i hi
  simp only [Vector.length_toList] at hi
  by_cases him : i < maskLen L n
  · by_cases hi0 : i = 0
    · subst hi0
      rw [hEM] at h0'
      have ht := xor_cancel_left h0'
      have ht' := congrArg UInt8.toNat ht
      rw [topBits_toNat, topBits_toNat] at ht'
      rw [headD_eq_getD, headD_eq_getD] at ht' hlow
      apply UInt8.toNat_inj.mp
      rw [← Nat.div_add_mod' (u.toList.getD 0 0).toNat (2 ^ (8 - unused n)),
        ← Nat.div_add_mod' (u'.toList.getD 0 0).toNat (2 ^ (8 - unused n)), ht', hlow]
    · have := congrArg (fun v : Vector UInt8 (maskLen L n - 1) => v[i - 1]'(by omega)) hmid
      simp only [Vector.getElem_ofFn] at this
      rwa [show i - 1 + 1 = i by omega] at this
  · have := hM' i hi
    simp only [him, ↓reduceIte] at this
    exact this

theorem card_progMap :
    Fintype.card (Fin (2 ^ (bits n - 1 - 8)) × Vector UInt8 (mgfBlocks L n * L)) =
      Fintype.card (Vector UInt8 L × (Fin (mgfBlocks L n) → Vector UInt8 L)) *
        Fintype.card (Fin (2 ^ (8 - unused n)) × Vector UInt8 (maskLen L n - 1)) := by
  have hE := emLen_eq hL hbits (n := n)
  have hm := maskLen_ge hL hbits (n := n)
  have hu := unused_lt hL hbits (n := n)
  have hb := emBits_eq hL hbits (n := n)
  simp only [Fintype.card_prod, Fintype.card_fin, card_vector, Fintype.card_fun]
  rw [← Nat.pow_mul]
  simp only [show (256 : ℕ) = 2 ^ 8 by norm_num, ← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  rw [Nat.mul_comm L (mgfBlocks L n)]
  generalize mgfBlocks L n * L = P
  omega

end ProgMap

theorem dist (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) {salt : List UInt8}
    (hsalt : salt.length = L) :
    (do
      let j ← ($ᵗ Fin (2 ^ (bits n - 1 - 8)) : ProbComp _)
      program L n (256 * j.val + 0xbc) salt) =ᵈ
    (do
      let h ← ($ᵗ Vector UInt8 L : ProbComp _)
      let bs ← sampleBlocks L (mgfBlocks L n)
      pure (h, blockEntries h bs)) := by
  let G := fun p : Vector UInt8 L × (Fin (mgfBlocks L n) → Vector UInt8 L) =>
    (p.1, blockEntries p.1 (List.ofFn p.2))
  have e1 : (do
      let j ← ($ᵗ Fin (2 ^ (bits n - 1 - 8)) : ProbComp _)
      program L n (256 * j.val + 0xbc) salt) =
        G <$> ((fun a => (progMap L n salt a).1) <$>
          ($ᵗ (Fin (2 ^ (bits n - 1 - 8)) × Vector UInt8 (mgfBlocks L n * L)) : ProbComp _)) := by
    rw [Functor.map_map, SampleableType.uniformSample_prod_eq_bind]
    simp only [program, map_bind, map_pure]
    refine bind_congr fun j => bind_congr fun u => ?_
    rw [programWith_progMap]
  rw [e1]
  refine (EvalDistEq.map (map_fst_uniform _ (progMap_injective hL hbits hsalt)
    (card_progMap hL hbits)) G).trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [map_bind, map_pure, G]
  refine EvalDistEq.bind_right _ fun h => ?_
  refine EvalDistEq.symm ((EvalDistEq.bind_left (sampleBlocks_eq_ofFn _) _).trans ?_)
  rw [map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]
  exact EvalDistEq.refl _

def emOf (L n : ℕ) (salt : List UInt8) (h : Vector UInt8 L) (bs : List (Vector UInt8 L)) :
    List UInt8 :=
  RsaPss.clearLeftmostBits (unused n) (List.zipWith (· ^^^ ·) (pDB L n salt)
    (((bs.map Vector.toList).flatten).take (maskLen L n))) ++ h.toList ++ [0xbc]

private theorem clearLeftmostBits_eq' (k : ℕ) (l : List UInt8) :
    RsaPss.clearLeftmostBits k l = Spec.RsaVerify.clearLeftmostBits k l := by
  cases l <;> rfl

theorem flatten_vectors (bs : List (Vector UInt8 L)) :
    (bs.map Vector.toList).flatten = (List.range (bs.length * L)).map fun k =>
      (bs.getD (k / L) (Vector.replicate L 0)).toList.getD (k % L) 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm,
      List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.ext_getElem (by simp)
      intro i h₁ h₂
      simp only [List.length_map, List.length_range] at h₂
      simp [Nat.div_eq_of_lt h₂, Nat.mod_eq_of_lt h₂, List.getD_eq_getElem?_getD, h₂]
    · refine List.map_congr_left fun k _ => ?_
      rcases Nat.eq_zero_or_pos L with hL | hL
      · subst hL; simp
      simp only [Function.comp_apply, Nat.add_comm L k, Nat.add_div_right _ hL,
        Nat.add_mod_right, List.getD_cons_succ]

theorem encode_of_answers (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n)
    (hsize : bits n ≤ 16384) {salt : List UInt8} (hsalt : salt.length = L)
    (f : List UInt8 → Vector UInt8 L) (M : List UInt8) (h : Vector UInt8 L)
    (bs : List (Vector UInt8 L)) (hbs : bs.length = mgfBlocks L n)
    (hh : f (List.replicate 8 0 ++ (f M).toList ++ salt) = h)
    (hb : ∀ c (hc : c < mgfBlocks L n), f (blockPt h c) = bs[c]) :
    emsaPssEncodeWith (m := Id) f salt M (bits n - 1) = some (emOf L n salt h bs) := by
  have hE := emLen_eq hL hbits (n := n)
  have hm := maskLen_ge hL hbits (n := n)
  have hmB := maskLen_le_blocks hL (n := n)
  have hEm : ⌈(bits n - 1) / 8⌉ = emLen n := rfl
  rw [emsaPssEncodeWith_id hL f]
  obtain ⟨EM, hEM⟩ := emsaPssEncode_isSome (hashFn hL f) M salt (emBits := bits n - 1)
    (by simp only [hashFn]; omega)
    (by rw [hEm]; have : emLen n ≤ 2048 := (by unfold emLen Spec.ceilDiv; omega); omega)
  rw [hEM]
  congr 1
  unfold emsaPssEncode at hEM
  dsimp only at hEM
  split at hEM
  · cases hEM
  split at hEM
  · cases hEM
  rename_i dbMask hmgf
  simp only [Option.some.injEq] at hEM
  subst hEM
  have key : ((hashFn hL f).hash (List.replicate 8 0 ++ ((hashFn hL f).hash M).toList ++ salt)).toList
      = h.toList := congrArg Vector.toList hh
  simp only [Spec.Block.xorBytes]
  rw [key] at hmgf ⊢
  set l := (bs.map Vector.toList).flatten with hl_def
  have hll : l.length = mgfBlocks L n * L := by
    rw [hl_def, flatten_vectors, List.length_map, List.length_range, hbs]
  have hmgf' : mgf1 (hashFn hL f) h.toList (maskLen L n) = some dbMask := hmgf
  rw [mgf1_slices hL f h.toList l (len := maskLen L n) (by
      have : emLen n ≤ 2048 := by unfold emLen Spec.ceilDiv; omega
      have : 1 * 2 ^ 32 ≤ L * 2 ^ 32 := Nat.mul_le_mul_right _ hL
      omega) (fun c hc => by
      rw [show h.toList ++ (I2OSP(c, 4)).getD [] = blockPt h c from rfl, hb c hc]
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_ofFn, hl_def, flatten_vectors,
        getD_map_range _ (by
          rw [hbs]
          have : c * L + i < (c + 1) * L := by rw [Nat.succ_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hc))]
      simp only [Nat.mul_comm c L, Nat.mul_add_div hL, Nat.div_eq_of_lt hi, Nat.add_zero,
        Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi]
      rw [List.getD_eq_getElem?_getD (l := bs), List.getElem?_eq_getElem (by rw [hbs]; exact hc)]
      simp [hi])] at hmgf'
  cases hmgf'
  have hfL : (hashFn hL f).L = L := rfl
  simp only [hfL, hEm]
  have hDB : List.replicate (emLen n - salt.length - L - 2) (0 : UInt8) ++ [1] ++ salt =
      pDB L n salt := by
    rw [hsalt, show emLen n - L - L - 2 = emLen n - 2 * L - 2 by omega]; rfl
  have hmask : (List.range (maskLen L n)).map (fun i => l.getD i 0) = l.take (maskLen L n) := by
    apply List.ext_getElem (by simp; omega)
    intro i h₁ h₂
    simp only [List.length_map, List.length_range] at h₁
    simp [List.getElem?_eq_getElem (by omega : i < l.length)]
  rw [hDB, hmask, emOf, clearLeftmostBits_eq']
  rfl

theorem blocks_programWith (y : ℕ) (salt u : List UInt8) :
    (programWith L n y salt u).2.map Prod.snd =
      (List.range (mgfBlocks L n)).map (pBlock L n y salt u) := by
  rw [programWith_eq, List.map_map]; rfl

theorem emOf_programWith (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) {y : ℕ}
    (hy : validRep n y = true) {salt : List UInt8} (hsalt : salt.length = L) (u : List UInt8) :
    emOf L n salt (programWith L n y salt u).1 ((programWith L n y salt u).2.map Prod.snd) =
      (I2OSP(y, emLen n)).getD [] := by
  have hmB := maskLen_le_blocks hL (n := n)
  rw [blocks_programWith]
  have hflat : (((List.range (mgfBlocks L n)).map (Vector.toList ∘ pBlock L n y salt u)).flatten).take
      (maskLen L n) = (List.range (maskLen L n)).map fun i => (pMask L n y salt u).getD i 0 := by
    have : (Vector.toList ∘ pBlock L n y salt u) = fun c =>
        List.ofFn fun i : Fin L => (pMask L n y salt u).getD (c * L + i) 0 := by
      funext c; simp [pBlock, Vector.toList_ofFn]
    rw [this, flatten_blocks L (fun i => (pMask L n y salt u).getD i 0), ← List.map_take,
      List.take_range, Nat.min_eq_left hmB]
  rw [emOf, List.map_map, hflat, clearLeftmostBits_eq']
  exact em_programmed hL hbits hy hsalt

theorem dist_rep (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) {salt : List UInt8}
    (hsalt : salt.length = L) :
    (do
      let j ← ($ᵗ Fin (2 ^ (bits n - 1 - 8)) : ProbComp _)
      let o ← program L n (256 * j.val + 0xbc) salt
      pure (256 * j.val + 0xbc, o)) =ᵈ
    (do
      let h ← ($ᵗ Vector UInt8 L : ProbComp _)
      let bs ← sampleBlocks L (mgfBlocks L n)
      pure (os2ip (emOf L n salt h bs), h, blockEntries h bs)) := by
  let F := fun o : Vector UInt8 L × List (List UInt8 × Vector UInt8 L) =>
    (os2ip (emOf L n salt o.1 (o.2.map Prod.snd)), o)
  have e1 : (do
      let j ← ($ᵗ Fin (2 ^ (bits n - 1 - 8)) : ProbComp _)
      let o ← program L n (256 * j.val + 0xbc) salt
      pure (256 * j.val + 0xbc, o)) =
        F <$> (do
          let j ← ($ᵗ Fin (2 ^ (bits n - 1 - 8)) : ProbComp _)
          program L n (256 * j.val + 0xbc) salt) := by
    simp only [program, map_bind, map_pure, bind_assoc, pure_bind]
    refine bind_congr fun j => bind_congr fun u => ?_
    have hy := validRep_of_fin hbits j
    simp only [F]
    have ho := os2ip_pEM hL hbits hy
    simp only [pEM] at ho
    rw [emOf_programWith hL hbits hy hsalt, ho]
  rw [e1]
  refine (EvalDistEq.map (dist hL hbits hsalt) F).trans ?_
  simp only [map_bind, map_pure, F]
  have hsnd : ∀ (h : Vector UInt8 L) (bs : List (Vector UInt8 L)),
      (blockEntries h bs).map Prod.snd = bs := by
    intro h bs
    rw [blockEntries, blockEntriesFrom_eq]
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [List.getElem?_eq_getElem h₂]
  simp only [hsnd]
  exact EvalDistEq.refl _

end RsaPss.Proofs.Euf.Program
