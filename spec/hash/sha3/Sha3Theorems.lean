module

public import Sha3
public import CeilDivTheorems
import BlockTheorems
import ByteTheorems
import EndianTheorems
import all Block
import all Byte
import all Endian
import all CeilDiv
import all Notation
import all Padding
import all Sha3

/-!
# SHA-3 and SHAKE: theorems and examples for `Sha3.lean`

Sources:
- Examples: the messages of 0 and 1600 bits of
  [NIST's example values](https://csrc.nist.gov/projects/cryptographic-standards-and-guidelines/example-values)
-/

namespace Spec.Sha3

open Spec.Notation

/-! ## Theorems -/

/-- The step mappings, bit by bit, are the formulas of Algs. 1–4 and 6. -/
public theorem stepMappings_bit (A : State) (ir : Int) (x y : Fin 5) (z : Fin 64) :
    (θ A)[x, y, z] = (A[x, y, z] ^^
      ((A[x - 1, 0, z] ^^ A[x - 1, 1, z] ^^ A[x - 1, 2, z] ^^ A[x - 1, 3, z] ^^ A[x - 1, 4, z]) ^^
       (A[x + 1, 0, z - 1] ^^ A[x + 1, 1, z - 1] ^^ A[x + 1, 2, z - 1] ^^ A[x + 1, 3, z - 1] ^^
        A[x + 1, 4, z - 1])))
    ∧ (ρ A)[x, y, z] = A[x, y, z - Fin.ofNat 64 (offset x y)]
    ∧ (π A)[x, y, z] = A[x + 3 * y, x, z]
    ∧ (χ A)[x, y, z] = (A[x, y, z] ^^ ((A[x + 1, y, z] ^^ true) && A[x + 2, y, z]))
    ∧ (ι A ir)[x, y, z] =
      if x = 0 ∧ y = 0 then (A[x, y, z] ^^ (RC ir).toBitVec[z.val]) else A[x, y, z] := by
  have hlane : ∀ (f : Fin 5 → Fin 5 → UInt64) (x y : Fin 5), (ofLanes f)[x, y] = f x y := by
    intro f x y
    rcases x with ⟨_ | _ | _ | _ | _ | x, hx⟩ <;>
      rcases y with ⟨_ | _ | _ | _ | _ | y, hy⟩ <;> first | rfl | omega
  have hrotl : ∀ (a : UInt64) (n z : Fin 64),
      (ROTL^n a).toBitVec[z.val] = a.toBitVec[(z - n).val] := by
    intro a n z
    show ((a <<< n.val.toUInt64) ||| (a >>> (64 - n.val).toUInt64)).toBitVec[z.val] = _
    have h1 : (n.val.toUInt64.toBitVec % 64).toNat = n.val := by simp
    have h2 : ((64 - n.val).toUInt64.toBitVec % 64).toNat = (64 - n.val) % 64 := by simp
    simp only [← BitVec.getLsbD_eq_getElem, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
      UInt64.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.shiftLeft_eq',
      BitVec.ushiftRight_eq', h1, h2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have hz := z.isLt
    have hn := n.isLt
    simp only [Fin.sub_def]
    by_cases h : z.val < n.val
    · have e : (64 - n.val + z.val) % 64 = 64 - n.val + z.val := by omega
      have e2 : (64 - n.val) % 64 = 64 - n.val := by omega
      simp [h, e, e2]
    · have e : (64 - n.val + z.val) % 64 = z.val - n.val := by omega
      rw [e]
      by_cases h0 : n.val = 0
      · simp [h0]
      · have e2 : (64 - n.val) % 64 = 64 - n.val := by omega
        simp [h, e2, hz]
        rw [BitVec.getLsbD_of_ge _ _ (by omega)]
        simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [θ, State.bit, hlane, UInt64.toBitVec_xor, BitVec.getElem_xor, hrotl,
      Bool.xor_assoc]
  · simp only [ρ, State.bit, hlane, hrotl]
  · simp only [π, State.bit, hlane]
  · simp only [χ, State.bit, hlane, UInt64.toBitVec_xor, UInt64.toBitVec_and,
      UInt64.toBitVec_not, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not,
      Bool.xor_true]
  · simp only [ι, State.bit, hlane]
    split <;> simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]

/-- The conversions of §3.1.2 and §3.1.3 are inverse. -/
public theorem stateOfString_stringOfState (A : State) :
    stateOfString (stringOfState A) = A
    ∧ ∀ S : List Bool, S.length = 1600 → stringOfState (stateOfString S) = S := by
  have hlane : ∀ (f : Fin 5 → Fin 5 → UInt64) (x y : Fin 5), (ofLanes f)[x, y] = f x y := by
    intro f x y
    rcases x with ⟨_ | _ | _ | _ | _ | x, hx⟩ <;>
      rcases y with ⟨_ | _ | _ | _ | _ | y, hy⟩ <;> first | rfl | omega
  have hlength : ∀ B : State, (stringOfState B).length = 1600 := by simp [stringOfState]
  have hget : ∀ (B : State) (k : Nat) (hk : k < 1600),
      (stringOfState B)[k]'(by rw [hlength]; omega)
        = B[⟨k / 64 % 5, by omega⟩, ⟨k / 320, by omega⟩, ⟨k % 64, by omega⟩] := by
    intro B k hk
    have hc : ∀ {x y x' y' : Fin 5} {z z' : Fin 64}, x.val = x'.val → y.val = y'.val →
        z.val = z'.val → B[x, y, z] = B[x', y', z'] := by
      intro x y x' y' z z' h1 h2 h3
      rw [Fin.ext h1, Fin.ext h2, Fin.ext h3]
    simp only [stringOfState, List.getElem_append, List.length_append, List.length_map,
      List.length_finRange, List.getElem_map, List.getElem_finRange]
    repeat' split
    all_goals (apply hc <;> simp <;> omega)
  have hbit : ∀ (L : List Bool) (z : Fin 64),
      (UInt64.ofNat (BitVec.ofBoolListLE L).toNat).toBitVec[z.val] = L.getD z false := by
    intro L z
    rw [← BitVec.getLsbD_eq_getElem]
    simp [UInt64.toBitVec_ofNat', z.isLt]
  constructor
  · apply Vector.ext
    intro i hi
    have h := hlane (fun x y => UInt64.ofNat (BitVec.ofBoolListLE
      (((stringOfState A).drop (64 * (5 * y.val + x.val))).take 64)).toNat)
      ⟨i % 5, by omega⟩ ⟨i / 5, by omega⟩
    simp only [State.lane, show i % 5 + 5 * (i / 5) = i by omega] at h
    refine h.trans ?_
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getElem_eq
    intro z hz
    rw [hbit _ ⟨z, hz⟩]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hz,
      ↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [hlength]; omega), Option.getD_some, hget _ _ (by omega)]
    simp only [State.bit, State.lane]
    have e1 : (64 * (5 * (i / 5) + i % 5) + z) / 64 % 5
        + 5 * ((64 * (5 * (i / 5) + i % 5) + z) / 320) = i := by omega
    have e2 : (64 * (5 * (i / 5) + i % 5) + z) % 64 = z := by omega
    simp only [e1, e2]
  · intro S hS
    apply List.ext_getElem (by rw [hlength, hS])
    intro k hk hk'
    have hk1600 : k < 1600 := by rw [hlength] at hk; exact hk
    rw [hget _ k hk1600]
    have h := hlane (fun x y => UInt64.ofNat (BitVec.ofBoolListLE
      ((S.drop (64 * (5 * y.val + x.val))).take 64)).toNat)
      ⟨k / 64 % 5, by omega⟩ ⟨k / 320, by omega⟩
    simp only [State.bit]
    rw [stateOfString, h, hbit _ ⟨k % 64, by omega⟩]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      show k % 64 < 64 by omega, ↓reduceIte,
      show 64 * (5 * (k / 320) + k / 64 % 5) + k % 64 = k by omega]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- The first `n` bytes of SHAKE do not depend on how many bytes are asked for (§4). -/
public theorem SHAKE_prefix (M : List UInt8) {n m : Nat} (h : n ≤ m) :
    SHAKE128 M (8 * n) = (SHAKE128 M (8 * m)).take n
    ∧ SHAKE256 M (8 * n) = (SHAKE256 M (8 * m)).take n := by
  have hsq : ∀ (f : List Bool → List Bool) (r k j : Nat) (S : List Bool),
      squeeze f r k S <+: squeeze f r (k + j) S := by
    intro f r k
    induction k with
    | zero => intro j S; simp [squeeze]
    | succ k ih =>
      intro j S
      rw [Nat.add_right_comm, squeeze, squeeze]
      exact (List.prefix_append_right_inj _).mpr (ih j _)
  have hlen : ∀ (r k : Nat) (S : List Bool), r ≤ 1600 → S.length = 1600 →
      (squeeze KECCAK-p[1600, 24] r k S).length = k * r := by
    intro r k
    induction k with
    | zero => intro S _ _; simp [squeeze]
    | succ k ih =>
      intro S hr hS
      have hf : (KECCAK-p[1600, 24] S).length = 1600 := by simp [keccakP, stringOfState]
      rw [squeeze, List.length_append, ih _ hr hf, List.length_take, hS, Nat.min_eq_left hr,
        Nat.succ_mul, Nat.add_comm]
  have hK : ∀ (c : Nat) (hc : ValidRate (1600 - c)) (N : List Bool) (d d' : Nat), d ≤ d' →
      KECCAK c N d hc = (KECCAK c N d' hc).take d ∧ (KECCAK c N d' hc).length = d' := by
    intro c hc N d d' hd
    have hr := hc.1
    have hS : ∀ (L : List (List Bool)) (S : List Bool), S.length = 1600 →
        (L.foldl (absorbBlock KECCAK-p[1600, 24] (1600 - c)) S).length = 1600 := by
      intro L
      induction L with
      | nil => intro S hS; exact hS
      | cons P L ih =>
        intro S _
        exact ih _ (by simp [absorbBlock, keccakP, stringOfState])
    simp only [KECCAK, SPONGE]
    generalize hT : (List.foldl _ _ _) = T
    have hT1600 : T.length = 1600 := by rw [← hT]; exact hS _ _ (List.length_replicate ..)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le
      (show ⌈d / (1600 - c)⌉ ≤ ⌈d' / (1600 - c)⌉ from Nat.div_le_div_right (by omega))
    have hd1 := Spec.le_ceilDiv_mul d (1600 - c) hr
    have hd2 := Spec.le_ceilDiv_mul d' (1600 - c) hr
    obtain ⟨t, ht⟩ := hsq KECCAK-p[1600, 24] (1600 - c) ⌈d / (1600 - c)⌉ j T
    have hl := hlen (1600 - c) ⌈d / (1600 - c)⌉ T (by omega) hT1600
    have hl' := hlen (1600 - c) ⌈d' / (1600 - c)⌉ T (by omega) hT1600
    refine ⟨?_, ?_⟩
    · rw [List.take_take, Nat.min_eq_left hd, hj, ← ht,
        List.take_append_of_le_length (by omega)]
    · rw [List.length_take, hl']
      exact Nat.min_eq_left hd2
  have hb2h : ∀ (Z : List Bool) (n : Nat), 8 * n ≤ Z.length →
      b2h (Z.take (8 * n)) = (b2h Z).take n := by
    intro Z n hn
    apply List.ext_getElem
    · simp [b2h, Spec.zeroPad]
      omega
    · intro i h1 h2
      simp only [b2h, List.getElem_take, List.getElem_map, List.getElem_range]
      congr 2
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      have hi : i < n := by simp [b2h, Spec.zeroPad] at h1; omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
        List.getElem?_take_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · simp only [SHAKE128]
    rw [(hK 256 (by decide) _ (8 * n) (8 * m) (by omega)).1,
      hb2h _ _ (by rw [(hK 256 (by decide) _ (8 * m) (8 * m) (Nat.le_refl _)).2]; omega)]
  · simp only [SHAKE256]
    rw [(hK 512 (by decide) _ (8 * n) (8 * m) (by omega)).1,
      hb2h _ _ (by rw [(hK 512 (by decide) _ (8 * m) (8 * m) (Nat.le_refl _)).2]; omega)]

/-! ## Compiled code runs a sponge on bytes

The definitions above run slowly as compiled code: they work on lists of bits and compute the
round constants bit by bit. The `@[csimp]` theorems below make compiled code run SHA-3 and SHAKE
as a sponge on a 200-byte state with a lane-based KECCAK-f[1600] instead. A `@[csimp]` lemma acts
only on code compiled after it, so a module whose code calls SHA-3 or SHAKE imports this one.
-/

section Fast

open Spec.Block (chunks)
open Spec.Endian (leValue leFixedBytes)

/-- The round constants `RC ir` for `ir = 0, …, 23`. -/
def roundConstants : Vector UInt64 24 :=
  #v[0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
     0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
     0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
     0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
     0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
     0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

theorem roundConstants_eq : ∀ i : Fin 24, roundConstants[i] = RC i := by decide +kernel

/-- Rotate a lane left by `n < 64` bits. -/
def rotl (n : Nat) (a : UInt64) : UInt64 := (a <<< n.toUInt64) ||| (a >>> (64 - n).toUInt64)

/-- `Rnd`, lane by lane, with the exclusive-ors grouped to the right as `⊕` groups them. -/
def roundLanes (A : State) (i : Fin 24) : State :=
  let C0 := A[0] ^^^ (A[5] ^^^ (A[10] ^^^ (A[15] ^^^ A[20])))
  let C1 := A[1] ^^^ (A[6] ^^^ (A[11] ^^^ (A[16] ^^^ A[21])))
  let C2 := A[2] ^^^ (A[7] ^^^ (A[12] ^^^ (A[17] ^^^ A[22])))
  let C3 := A[3] ^^^ (A[8] ^^^ (A[13] ^^^ (A[18] ^^^ A[23])))
  let C4 := A[4] ^^^ (A[9] ^^^ (A[14] ^^^ (A[19] ^^^ A[24])))
  let D0 := C4 ^^^ rotl 1 C1
  let D1 := C0 ^^^ rotl 1 C2
  let D2 := C1 ^^^ rotl 1 C3
  let D3 := C2 ^^^ rotl 1 C4
  let D4 := C3 ^^^ rotl 1 C0
  let B00 := rotl 0 (A[0] ^^^ D0)
  let B10 := rotl 44 (A[6] ^^^ D1)
  let B20 := rotl 43 (A[12] ^^^ D2)
  let B30 := rotl 21 (A[18] ^^^ D3)
  let B40 := rotl 14 (A[24] ^^^ D4)
  let B01 := rotl 28 (A[3] ^^^ D3)
  let B11 := rotl 20 (A[9] ^^^ D4)
  let B21 := rotl 3 (A[10] ^^^ D0)
  let B31 := rotl 45 (A[16] ^^^ D1)
  let B41 := rotl 61 (A[22] ^^^ D2)
  let B02 := rotl 1 (A[1] ^^^ D1)
  let B12 := rotl 6 (A[7] ^^^ D2)
  let B22 := rotl 25 (A[13] ^^^ D3)
  let B32 := rotl 8 (A[19] ^^^ D4)
  let B42 := rotl 18 (A[20] ^^^ D0)
  let B03 := rotl 27 (A[4] ^^^ D4)
  let B13 := rotl 36 (A[5] ^^^ D0)
  let B23 := rotl 10 (A[11] ^^^ D1)
  let B33 := rotl 15 (A[17] ^^^ D2)
  let B43 := rotl 56 (A[23] ^^^ D3)
  let B04 := rotl 62 (A[2] ^^^ D2)
  let B14 := rotl 55 (A[8] ^^^ D3)
  let B24 := rotl 39 (A[14] ^^^ D4)
  let B34 := rotl 41 (A[15] ^^^ D0)
  let B44 := rotl 2 (A[21] ^^^ D1)
  #v[(B00 ^^^ (~~~B10 &&& B20)) ^^^ roundConstants[i],
     B10 ^^^ (~~~B20 &&& B30),
     B20 ^^^ (~~~B30 &&& B40),
     B30 ^^^ (~~~B40 &&& B00),
     B40 ^^^ (~~~B00 &&& B10),
     B01 ^^^ (~~~B11 &&& B21),
     B11 ^^^ (~~~B21 &&& B31),
     B21 ^^^ (~~~B31 &&& B41),
     B31 ^^^ (~~~B41 &&& B01),
     B41 ^^^ (~~~B01 &&& B11),
     B02 ^^^ (~~~B12 &&& B22),
     B12 ^^^ (~~~B22 &&& B32),
     B22 ^^^ (~~~B32 &&& B42),
     B32 ^^^ (~~~B42 &&& B02),
     B42 ^^^ (~~~B02 &&& B12),
     B03 ^^^ (~~~B13 &&& B23),
     B13 ^^^ (~~~B23 &&& B33),
     B23 ^^^ (~~~B33 &&& B43),
     B33 ^^^ (~~~B43 &&& B03),
     B43 ^^^ (~~~B03 &&& B13),
     B04 ^^^ (~~~B14 &&& B24),
     B14 ^^^ (~~~B24 &&& B34),
     B24 ^^^ (~~~B34 &&& B44),
     B34 ^^^ (~~~B44 &&& B04),
     B44 ^^^ (~~~B04 &&& B14)]

/-- KECCAK-f[1600] on the state array: 24 rounds. -/
def keccakF (A : State) : State := (List.finRange 24).foldl roundLanes A

theorem keccakP_eq (S : List Bool) :
    keccakP 24 S = stringOfState (keccakF (stateOfString S)) := by
  have hround : ∀ (A : State) (i : Fin 24), roundLanes A i = Rnd A i := by
    intro A i
    simp only [Rnd, ι, ← roundConstants_eq]
    rfl
  have h : List.range 24 = (List.finRange 24).map Fin.val := by decide
  rw [keccakP, keccakF, h, List.foldl_map]
  congr 2
  funext A i
  rw [hround]
  congr 1
  simp [ℓ]

/-- The state as 200 bytes: lane `i` at bytes `8 i` to `8 i + 7`, the least significant
first. -/
abbrev StateBytes := Vector UInt8 200

def laneOfBytes (B : List UInt8) : UInt64 := UInt64.ofNat (leValue B)

def bytesOfLane (a : UInt64) : List UInt8 := leFixedBytes 8 ⟨a.toNat, a.toNat_lt_size⟩

theorem length_bytesOfLane (a : UInt64) : (bytesOfLane a).length = 8 :=
  Spec.Endian.length_leFixedBytes 8 _

def stateOfBytes (S : StateBytes) : State :=
  ⟨((chunks 8 S.toList (by simp)).map laneOfBytes).toArray,
    by simp [Spec.Block.chunks_length]⟩

def bytesOfState (A : State) : StateBytes :=
  ⟨(A.toList.flatMap bytesOfLane).toArray, by
    simp [List.length_flatMap, length_bytesOfLane, List.map_const']⟩

theorem bytesOfState_stateOfBytes (S : StateBytes) : bytesOfState (stateOfBytes S) = S := by
  apply Vector.toList_inj.mp
  simp only [stateOfBytes, bytesOfState, Vector.toList_mk, List.flatMap_map]
  conv => rhs; rw [← Spec.Block.flatten_chunks 8 S.toList (by simp)]
  rw [List.flatMap_def]
  congr 1
  conv => rhs; rw [← List.map_id (chunks 8 S.toList _)]
  refine List.map_congr_left fun B hB => ?_
  have hB8 := Spec.Block.chunks_mem_length 8 _ _ B hB
  have hlt : leValue B < 2 ^ 64 := by
    have := Spec.Endian.leValue_lt B
    rw [hB8] at this
    exact this
  rw [bytesOfLane, laneOfBytes]
  conv => rhs; rw [← Spec.Endian.leFixedBytes_leValue B]
  exact Spec.Endian.leFixedBytes_congr hB8.symm _ _ (by simp [Nat.mod_eq_of_lt hlt])

/-- KECCAK-f[1600] on the bytes. -/
def permute (S : StateBytes) : StateBytes := bytesOfState (keccakF (stateOfBytes S))

/-- Step 6 of Alg. 8 for one block of at most 200 bytes. -/
def absorbBytes (S : StateBytes) (block : List UInt8) : StateBytes :=
  permute
    ⟨(S.toList.zipWith (· ^^^ ·) (block ++ List.replicate (200 - block.length) 0)).toArray,
      by simp; omega⟩

/-- Steps 8 and 10 of Alg. 8, `n` times, at the rate of `r` bytes. -/
def squeezeBytes (r : Nat) : Nat → StateBytes → List UInt8
  | 0, _ => []
  | n + 1, S => S.toList.take r ++ squeezeBytes r n (permute S)

/-- `pad10*1` for an `m`-byte message at the rate of `r` bytes, with the suffix in its first
byte `pad` (Appendix B.2). -/
def padBytes (r : Nat) (pad : UInt8) (m : Nat) : List UInt8 :=
  if r - m % r = 1 then [pad ||| 0x80] else pad :: List.replicate (r - m % r - 2) 0 ++ [0x80]

theorem length_padBytes_mod {r : Nat} (hr : 0 < r) (pad : UInt8) (M : List UInt8) :
    (M ++ padBytes r pad M.length).length % r = 0 := by
  have h1 := Nat.mod_lt M.length hr
  have h2 := Nat.div_add_mod M.length r
  have hl : (padBytes r pad M.length).length = r - M.length % r := by
    simp only [padBytes]
    split <;> simp <;> omega
  rw [List.length_append, hl]
  have e : M.length + (r - M.length % r) = r * (M.length / r + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [e, Nat.mul_mod_right]

/-- `SPONGE` at the rate of `r` bytes with `outLength` bytes of output, for a message of
whole bytes whose suffix is in the first byte `pad` of the padding. -/
def sponge (r : Nat) (hr : 0 < r) (pad : UInt8) (outLength : Nat) (M : List UInt8) :
    List UInt8 :=
  let P := M ++ padBytes r pad M.length
  let S := (chunks r P (length_padBytes_mod hr pad M)).foldl absorbBytes (Vector.replicate 200 0)
  (squeezeBytes r ⌈outLength / r⌉ S).take outLength

/-- The byte sponge is `SPONGE` on the bits of `h2b`. -/
theorem sponge_eq (b : Nat) (hb : 0 < b) (pad : UInt8) (sfx : List Bool) (outLength : Nat)
    (hr : ValidRate (8 * b)) (hk : sfx.length ≤ 6)
    (h1 : h2b [pad ||| 0x80] = sfx ++ [true] ++ List.replicate (6 - sfx.length) false ++ [true])
    (h2 : h2b [pad] = sfx ++ [true] ++ List.replicate (7 - sfx.length) false) (M : List UInt8) :
    sponge b hb pad outLength M
      = b2h (SPONGE KECCAK-p[1600, 24] pad10star1 (8 * b) (pad10star1_mod hr.1)
          (h2b M ++ sfx) (8 * outLength) hr) := by
  -- `h2b` of bytes
  have h2b_cons : ∀ (h : UInt8) (H : List UInt8),
      h2b (h :: H) = ((List.range 8).map fun j => h.toNat.testBit j) ++ h2b H :=
    fun _ _ => rfl
  have h2b_append : ∀ X Y : List UInt8, h2b (X ++ Y) = h2b X ++ h2b Y :=
    fun _ _ => List.flatMap_append
  have length_h2b : ∀ H : List UInt8, (h2b H).length = 8 * H.length := by
    intro H
    simp [h2b, List.length_flatMap, List.map_const', Nat.mul_comm]
  have h2b_replicate_zero :
      ∀ k : Nat, h2b (List.replicate k 0) = List.replicate (8 * k) false := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, h2b_cons, ih, show 8 * (k + 1) = 8 + 8 * k by omega,
        ← List.replicate_append_replicate]
      rfl
  have take_h2b : ∀ (H : List UInt8) (n : Nat), (h2b H).take (8 * n) = h2b (H.take n) := by
    intro H
    induction H with
    | nil => simp [h2b]
    | cons h H ih =>
      intro n
      cases n with
      | zero => simp [h2b]
      | succ n =>
        rw [h2b_cons, List.take_succ_cons, h2b_cons, show 8 * (n + 1) = 8 + 8 * n by omega,
          List.take_append, List.take_of_length_le (by simp), List.length_map, List.length_range,
          Nat.add_sub_cancel_left, ih]
  have getD_h2b : ∀ (H : List UInt8) (i j : Nat) (hi : i < H.length), j < 8 →
      (h2b H).getD (8 * i + j) false = H[i].toNat.testBit j := by
    intro H
    induction H with
    | nil => intro i j hi; simp at hi
    | cons h H ih =>
      intro i j hi hj
      rw [h2b_cons]
      cases i with
      | zero =>
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
        simp [hj]
      | succ i =>
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
          List.length_map, List.length_range, show 8 * (i + 1) + j - 8 = 8 * i + j by omega,
          ← List.getD_eq_getElem?_getD, ih i j (by simp at hi; omega) hj]
        rfl
  have b2h_h2b : ∀ H : List UInt8, b2h (h2b H) = H := by
    intro H
    have hbyte : ∀ a : UInt8,
        UInt8.ofNat ((List.range 8).map fun j => (a.toNat.testBit j).toNat * 2 ^ j).sum = a := by
      intro a
      have := Spec.Byte.of_all_bytes (p := fun a =>
        UInt8.ofNat ((List.range 8).map fun j => (a.toNat.testBit j).toNat * 2 ^ j).sum == a)
        (by decide +kernel) a
      simpa using this
    apply List.ext_getElem
    · simp [b2h, Spec.zeroPad, length_h2b]
    · intro i h1 h2
      simp only [b2h, Spec.zeroPad, length_h2b, List.getElem_map, List.getElem_range]
      have hpad : (8 - 8 * H.length % 8) % 8 = 0 := by omega
      rw [hpad, List.replicate_zero, List.append_nil]
      conv => rhs; rw [← hbyte H[i]]
      congr 2
      apply List.map_congr_left
      intro j hj
      rw [getD_h2b H i j h2 (List.mem_range.mp hj)]
  have h2b_zipWith : ∀ a b : List UInt8,
      h2b (a.zipWith (· ^^^ ·) b) = (h2b a).zipWith (· ^^ ·) (h2b b) := by
    intro a
    induction a with
    | nil => intro b; rfl
    | cons x a ih =>
      intro b
      cases b with
      | nil => simp [h2b]
      | cons y b =>
        rw [List.zipWith_cons_cons, h2b_cons, h2b_cons, h2b_cons, ih,
          List.zipWith_append (by simp)]
        congr 1
        simp [List.zipWith_map, UInt8.toNat_xor, Nat.testBit_xor]
  -- the bits of the 200-byte state
  have h2b_bytesOfLane : ∀ a : UInt64,
      h2b (bytesOfLane a) = (List.finRange 64).map fun z => a.toBitVec[z.val] := by
    have key : ∀ (k : Nat) (v : Fin (UInt8.size ^ k)),
        h2b (leFixedBytes k v) = (List.range (8 * k)).map fun i => v.val.testBit i := by
      intro k
      induction k with
      | zero => intro v; rfl
      | succ k ih =>
        intro v
        obtain ⟨n, hn⟩ := v
        rw [leFixedBytes, h2b_cons, ih, show 8 * (k + 1) = 8 + 8 * k by omega, List.range_add,
          List.map_append, List.map_map]
        congr 1
        · simp only [UInt8.toNat_ofNat', UInt8.size]
          apply List.map_congr_left
          intro j hj
          rw [List.mem_range] at hj
          rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.mod_mod, Nat.testBit_mod_two_pow]
          simp [hj]
        · apply List.map_congr_left
          intro i _
          simp only [Function.comp, UInt8.size]
          rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_div_two_pow, Nat.add_comm]
    intro a
    rw [bytesOfLane, key]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [BitVec.getElem_eq_testBit_toNat]
  have stringOfState_eq : ∀ A : State, stringOfState A = h2b (bytesOfState A).toList := by
    intro A
    have hflat : ∀ L : List UInt64, h2b (L.flatMap bytesOfLane)
        = L.flatMap fun a => (List.finRange 64).map fun z => a.toBitVec[z.val] := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih => rw [List.flatMap_cons, h2b_append, h2b_bytesOfLane, ih, List.flatMap_cons]
    have h25 : A.toList = [A[0], A[1], A[2], A[3], A[4], A[5], A[6], A[7], A[8], A[9], A[10],
        A[11], A[12], A[13], A[14], A[15], A[16], A[17], A[18], A[19], A[20], A[21], A[22],
        A[23], A[24]] := by
      rcases A with ⟨⟨l⟩, h⟩
      simp only [List.size_toArray] at h
      match l, h with
      | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl
    rw [show (bytesOfState A).toList = A.toList.flatMap bytesOfLane from rfl, hflat, h25]
    simp only [stringOfState, List.flatMap_cons, List.flatMap_nil, State.bit, State.lane,
      List.append_assoc, List.append_nil]
    rfl
  have h2b_permute : ∀ S : StateBytes,
      h2b (permute S).toList = KECCAK-p[1600, 24] (h2b S.toList) := by
    intro S
    have hS : stateOfString (h2b S.toList) = stateOfBytes S := by
      conv => lhs; rw [← bytesOfState_stateOfBytes S]
      rw [← stringOfState_eq, (stateOfString_stringOfState _).1]
    rw [keccakP_eq, hS, permute, ← stringOfState_eq]
  -- the sponge
  have hb200 : b ≤ 200 := by have := hr.2; omega
  have h2b_absorbBytes : ∀ (S : StateBytes) (B : List UInt8), B.length ≤ 200 →
      h2b (absorbBytes S B).toList
        = absorbBlock KECCAK-p[1600, 24] (8 * B.length) (h2b S.toList) (h2b B) := by
    intro S B hB
    rw [absorbBytes, h2b_permute, absorbBlock]
    congr 1
    rw [Vector.toList_mk, List.toList_toArray, h2b_zipWith, h2b_append, h2b_replicate_zero,
      show 8 * (200 - B.length) = 1600 - 8 * B.length by omega]
  have h2b_squeezeBytes : ∀ (n : Nat) (S : StateBytes),
      h2b (squeezeBytes b n S) = squeeze KECCAK-p[1600, 24] (8 * b) n (h2b S.toList) := by
    intro n
    induction n with
    | zero => intro S; rfl
    | succ n ih =>
      intro S
      rw [squeezeBytes, squeeze, h2b_append, ih, take_h2b, h2b_permute]
  have hlt := Nat.mod_lt M.length hb
  have hj : ((-((8 * M.length + sfx.length : Nat) : Int) - 2) % ((8 * b : Nat) : Int)).toNat
      = 8 * (b - M.length % b) - sfx.length - 2 := by
    have hm := Nat.div_add_mod M.length b
    have e : (-((8 * M.length + sfx.length : Nat) : Int) - 2)
        = ((8 * (b - M.length % b) - sfx.length - 2 : Nat) : Int)
          + ((8 * b : Nat) : Int) * (-((M.length / b : Nat) : Int) - 1) := by
      simp only [Int.mul_sub, Int.mul_neg, Int.mul_one, Int.natCast_mul, Int.mul_assoc]
      omega
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  have hbits : h2b (padBytes b pad M.length)
      = sfx ++ pad10star1 (8 * b) (8 * M.length + sfx.length) := by
    have hcons : ∀ (a : UInt8) (L : List UInt8), h2b (a :: L) = h2b [a] ++ h2b L :=
      fun a L => h2b_append [a] L
    have h80 : h2b [0x80] = List.replicate 7 false ++ [true] := by decide
    simp only [pad10star1]
    rw [hj]
    by_cases hq : b - M.length % b = 1
    · rw [show 8 * (b - M.length % b) - sfx.length - 2 = 6 - sfx.length by omega]
      simp only [padBytes, hq, ↓reduceIte, h1, List.append_assoc, List.cons_append,
        List.nil_append]
    · rw [show 8 * (b - M.length % b) - sfx.length - 2
          = (7 - sfx.length) + (8 * (b - M.length % b - 2) + 7) by omega]
      simp only [padBytes, hq, ↓reduceIte]
      rw [h2b_append, hcons, h2, h2b_replicate_zero, h80, ← List.replicate_append_replicate,
        ← List.replicate_append_replicate]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hP : (h2b M ++ sfx) ++ pad10star1 (8 * b) (h2b M ++ sfx).length
      = h2b (M ++ padBytes b pad M.length) := by
    rw [List.length_append, length_h2b, h2b_append, hbits, List.append_assoc]
  have hch : ∀ (X : List UInt8) (hX : X.length % b = 0) (hX' : (h2b X).length % (8 * b) = 0),
      chunks (8 * b) (h2b X) hX' = (chunks b X hX).map h2b := by
    intro X hX hX'
    have hflat : ∀ L : List (List UInt8), h2b L.flatten = (L.map h2b).flatten := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih => rw [List.flatten_cons, h2b_append, ih]; rfl
    have e : h2b X = ((chunks b X hX).map h2b).flatten := by
      conv => lhs; rw [← Spec.Block.flatten_chunks b X hX]
      exact hflat _
    rw [Spec.Block.chunks_congr e hX' (by rw [← e]; exact hX')]
    apply Spec.Block.chunks_flatten (by omega)
    intro B hB
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
    rw [length_h2b, Spec.Block.chunks_mem_length b X hX C hC]
  have habs : ∀ L : List (List UInt8), (∀ B ∈ L, B.length = b) → ∀ S : StateBytes,
      h2b (L.foldl absorbBytes S).toList
        = (L.map h2b).foldl (absorbBlock KECCAK-p[1600, 24] (8 * b)) (h2b S.toList) := by
    intro L
    induction L with
    | nil => intro _ S; rfl
    | cons B L ih =>
      intro hL S
      have hB := hL B (by simp)
      rw [List.foldl_cons, List.map_cons, List.foldl_cons,
        ih (fun B' h' => hL B' (by simp [h'])), h2b_absorbBytes S B (by omega), hB]
  have hMT := length_padBytes_mod hb pad M
  have hMT8 : (h2b (M ++ padBytes b pad M.length)).length % (8 * b) = 0 := by
    rw [length_h2b]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hMT
    rw [hk, ← Nat.mul_assoc, Nat.mul_mod_right]
  have hceil : ⌈(8 * outLength) / (8 * b)⌉ = ⌈outLength / b⌉ := by
    simp only [Spec.ceilDiv]
    rw [← Nat.div_div_eq_div_mul]
    congr 1
    omega
  rw [← b2h_h2b (sponge b hb pad outLength M)]
  congr 1
  simp only [sponge, SPONGE]
  rw [← take_h2b, h2b_squeezeBytes,
    habs _ (fun B hB => Spec.Block.chunks_mem_length _ _ _ B hB),
    Vector.toList_replicate, h2b_replicate_zero, ← hch _ hMT hMT8,
    Spec.Block.chunks_congr hP _ hMT8, hceil]

public def SHA3_224Fast (M : List UInt8) : List UInt8 := sponge 144 (by decide) 0x06 28 M

public def SHA3_256Fast (M : List UInt8) : List UInt8 := sponge 136 (by decide) 0x06 32 M

public def SHA3_384Fast (M : List UInt8) : List UInt8 := sponge 104 (by decide) 0x06 48 M

public def SHA3_512Fast (M : List UInt8) : List UInt8 := sponge 72 (by decide) 0x06 64 M

/-- For `d` not a multiple of 8, the definition of `SHAKE128`. -/
public def SHAKE128Fast (M : List UInt8) (d : Nat) : List UInt8 :=
  if d % 8 = 0 then sponge 168 (by decide) 0x1F (d / 8) M else SHAKE128 M d

/-- For `d` not a multiple of 8, the definition of `SHAKE256`. -/
public def SHAKE256Fast (M : List UInt8) (d : Nat) : List UInt8 :=
  if d % 8 = 0 then sponge 136 (by decide) 0x1F (d / 8) M else SHAKE256 M d

@[csimp] public theorem SHA3_224_eq_fast : @SHA3_224 = @SHA3_224Fast := by
  funext M
  exact (sponge_eq 144 (by decide) 0x06 [false, true] 28 (by decide) (by decide) (by decide)
    (by decide) M).symm

@[csimp] public theorem SHA3_256_eq_fast : @SHA3_256 = @SHA3_256Fast := by
  funext M
  exact (sponge_eq 136 (by decide) 0x06 [false, true] 32 (by decide) (by decide) (by decide)
    (by decide) M).symm

@[csimp] public theorem SHA3_384_eq_fast : @SHA3_384 = @SHA3_384Fast := by
  funext M
  exact (sponge_eq 104 (by decide) 0x06 [false, true] 48 (by decide) (by decide) (by decide)
    (by decide) M).symm

@[csimp] public theorem SHA3_512_eq_fast : @SHA3_512 = @SHA3_512Fast := by
  funext M
  exact (sponge_eq 72 (by decide) 0x06 [false, true] 64 (by decide) (by decide) (by decide)
    (by decide) M).symm

@[csimp] public theorem SHAKE128_eq_fast : @SHAKE128 = @SHAKE128Fast := by
  funext M d
  unfold SHAKE128Fast
  split
  · obtain ⟨k, rfl⟩ : ∃ k, d = 8 * k := ⟨d / 8, by omega⟩
    rw [Nat.mul_div_cancel_left k (by decide)]
    exact (sponge_eq 168 (by decide) 0x1F [true, true, true, true] k (by decide)
      (by decide) (by decide) (by decide) M).symm
  · rfl

@[csimp] public theorem SHAKE256_eq_fast : @SHAKE256 = @SHAKE256Fast := by
  funext M d
  unfold SHAKE256Fast
  split
  · obtain ⟨k, rfl⟩ : ∃ k, d = 8 * k := ⟨d / 8, by omega⟩
    rw [Nat.mul_div_cancel_left k (by decide)]
    exact (sponge_eq 136 (by decide) 0x1F [true, true, true, true] k (by decide)
      (by decide) (by decide) (by decide) M).symm
  · rfl

/-- `hash`, as compiled code runs it. -/
public def hashFast : (v : Variant) → List UInt8 → Vector UInt8 (digestLen v)
  | .sha3_224, M => ⟨(SHA3_224Fast M).toArray, by
      simp [← SHA3_224_eq_fast, (length_SHA3_SHAKE M 0).1]⟩
  | .sha3_256, M => ⟨(SHA3_256Fast M).toArray, by
      simp [← SHA3_256_eq_fast, (length_SHA3_SHAKE M 0).2.1]⟩
  | .sha3_384, M => ⟨(SHA3_384Fast M).toArray, by
      simp [← SHA3_384_eq_fast, (length_SHA3_SHAKE M 0).2.2.1]⟩
  | .sha3_512, M => ⟨(SHA3_512Fast M).toArray, by
      simp [← SHA3_512_eq_fast, (length_SHA3_SHAKE M 0).2.2.2.1]⟩

@[csimp] public theorem hash_eq_fast : @hash = @hashFast := by
  funext v M
  cases v <;> simp only [hash, hashFast, SHA3_224_eq_fast, SHA3_256_eq_fast, SHA3_384_eq_fast,
    SHA3_512_eq_fast]

end Fast

/-! ## Examples -/

open Spec.Block (chunks)

-- The messages of 0 and 1600 bits; for SHAKE, the first 256 bits of the output.
example : SHA3_224 [] = [0x6b, 0x4e, 0x03, 0x42, 0x36, 0x67, 0xdb, 0xb7, 0x3b, 0x6e, 0x15, 0x45,
    0x4f, 0x0e, 0xb1, 0xab, 0xd4, 0x59, 0x7f, 0x9a, 0x1b, 0x07, 0x8e, 0x3f, 0x5b, 0x5a, 0x6b,
    0xc7] := by
  decide +kernel

example : SHA3_256 [] = [0xa7, 0xff, 0xc6, 0xf8, 0xbf, 0x1e, 0xd7, 0x66, 0x51, 0xc1, 0x47, 0x56,
    0xa0, 0x61, 0xd6, 0x62, 0xf5, 0x80, 0xff, 0x4d, 0xe4, 0x3b, 0x49, 0xfa, 0x82, 0xd8, 0x0a,
    0x4b, 0x80, 0xf8, 0x43, 0x4a] := by
  decide +kernel

example : SHA3_384 [] = [0x0c, 0x63, 0xa7, 0x5b, 0x84, 0x5e, 0x4f, 0x7d, 0x01, 0x10, 0x7d, 0x85,
    0x2e, 0x4c, 0x24, 0x85, 0xc5, 0x1a, 0x50, 0xaa, 0xaa, 0x94, 0xfc, 0x61, 0x99, 0x5e, 0x71,
    0xbb, 0xee, 0x98, 0x3a, 0x2a, 0xc3, 0x71, 0x38, 0x31, 0x26, 0x4a, 0xdb, 0x47, 0xfb, 0x6b,
    0xd1, 0xe0, 0x58, 0xd5, 0xf0, 0x04] := by
  decide +kernel

example : SHA3_512 [] = [0xa6, 0x9f, 0x73, 0xcc, 0xa2, 0x3a, 0x9a, 0xc5, 0xc8, 0xb5, 0x67, 0xdc,
    0x18, 0x5a, 0x75, 0x6e, 0x97, 0xc9, 0x82, 0x16, 0x4f, 0xe2, 0x58, 0x59, 0xe0, 0xd1, 0xdc,
    0xc1, 0x47, 0x5c, 0x80, 0xa6, 0x15, 0xb2, 0x12, 0x3a, 0xf1, 0xf5, 0xf9, 0x4c, 0x11, 0xe3,
    0xe9, 0x40, 0x2c, 0x3a, 0xc5, 0x58, 0xf5, 0x00, 0x19, 0x9d, 0x95, 0xb6, 0xd3, 0xe3, 0x01,
    0x75, 0x85, 0x86, 0x28, 0x1d, 0xcd, 0x26] := by
  decide +kernel

example : SHAKE128 [] 256 = [0x7f, 0x9c, 0x2b, 0xa4, 0xe8, 0x8f, 0x82, 0x7d, 0x61, 0x60, 0x45,
    0x50, 0x76, 0x05, 0x85, 0x3e, 0xd7, 0x3b, 0x80, 0x93, 0xf6, 0xef, 0xbc, 0x88, 0xeb, 0x1a,
    0x6e, 0xac, 0xfa, 0x66, 0xef, 0x26] := by
  decide +kernel

example : SHAKE256 [] 256 = [0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13, 0x23, 0x3b, 0x3f,
    0xeb, 0x74, 0x3e, 0xeb, 0x24, 0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82, 0xb5, 0x0c,
    0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f] := by
  decide +kernel

example : SHA3_256 (List.replicate 200 0xA3) = [0x79, 0xf3, 0x8a, 0xde, 0xc5, 0xc2, 0x03, 0x07,
    0xa9, 0x8e, 0xf7, 0x6e, 0x83, 0x24, 0xaf, 0xbf, 0xd4, 0x6c, 0xfd, 0x81, 0xb2, 0x2e, 0x39,
    0x73, 0xc6, 0x5f, 0xa1, 0xbd, 0x9d, 0xe3, 0x17, 0x87] := by
  decide +kernel

-- §6.1: the rate is `1600 − c` bits with `c = 2d`.
example : [Variant.sha3_224, .sha3_256, .sha3_384, .sha3_512].all fun v =>
      8 * blockLen v == 1600 - 2 * (8 * digestLen v) := by
  decide

-- Table 1: b = 25 · 2^ℓ.
example : 25 * 2 ^ ℓ = 1600 := by decide

-- Table 2 is the output of Alg. 2.
example :
    let walk := (List.range 24).foldl
      (fun (l : List (Fin 5 × Fin 5)) _ => match l with
        | (x, y) :: _ => (y, 2 * x + 3 * y) :: l
        | [] => [])
      [(1, 0)]
    let steps := (walk.drop 1).reverse
    (steps.zipIdx.all fun ((x, y), t) => offset x y = (t + 1) * (t + 2) / 2)
      ∧ steps.Nodup ∧ (0, 0) ∉ steps ∧ offset 0 0 = 0 := by
  decide

-- Appendix B.1: h2b(A3 2E, 16) and its inverse.
example : h2b [0xA3, 0x2E] = [true, true, false, false, false, true, false, true,
      false, true, true, true, false, true, false, false]
    ∧ b2h (h2b [0xA3, 0x2E]) = [0xA3, 0x2E] := by
  decide

-- Alg. 9 with two, three and one bits to a multiple of 8.
example : pad10star1 8 6 = [true, true] ∧ pad10star1 8 5 = [true, false, true]
    ∧ pad10star1 8 7 = [true] ‖ List.replicate 7 false ‖ [true] := by
  decide

end Spec.Sha3
