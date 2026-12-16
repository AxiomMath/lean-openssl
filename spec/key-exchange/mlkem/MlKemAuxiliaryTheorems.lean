module

public import MlKemAuxiliary
import all MlKemAuxiliary
import all Butterfly
import all Block
import all CeilDiv
import all Notation
import all Padding
import all Sha3

/-!
# ML-KEM: theorems and examples for `MlKemAuxiliary.lean`

Sources:
- Examples: §4.2.1, Appendix A, and §4.3, Eqs. 4.12 and 4.13
-/

namespace Spec.Fips203

open Spec.Sha3

/-! ## Theorems -/

/-- `ByteDecode_d` and `ByteEncode_d` are inverse to each other, for every `d`. -/
public theorem ByteDecode_ByteEncode (d : Nat) :
    (∀ F : Vector (Fin (2 ^ d)) 256, ByteDecode d (ByteEncode d F) = F)
      ∧ ∀ B : Vector UInt8 (32 * d), ByteEncode d (ByteDecode d B) = B := by
  -- `∑ j < w, b_j · 2^j` is `a mod 2^w` when the `b_j` are the bits of `a`.
  have sum_testBit : ∀ (w : Nat) (f : Fin w → Bool) (a : Nat), (∀ j, f j = a.testBit j.val) →
      (∑ j < w, (f j).toNat * 2 ^ j.val) = a % 2 ^ w := by
    intro w f a hf
    simp only [hf]
    clear hf f
    induction w with
    | zero => simp [Nat.mod_one]
    | succ w ih =>
      rw [List.ofFn_succ_last, List.sum_append]
      simp only [Fin.val_castSucc, Fin.val_last, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [ih, Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]
  -- `w` bits make a number below `2^w`, whose bits are those bits.
  have sum_lt : ∀ (w : Nat) (f : Fin w → Bool), (∑ j < w, (f j).toNat * 2 ^ j.val) < 2 ^ w := by
    intro w
    induction w with
    | zero => simp
    | succ w ih =>
      intro f
      rw [List.ofFn_succ_last, List.sum_append]
      simp only [Fin.val_castSucc, Fin.val_last, List.sum_cons, List.sum_nil, Nat.add_zero]
      have := ih (fun j => f j.castSucc)
      have : (f (Fin.last w)).toNat * 2 ^ w ≤ 2 ^ w := by
        have := Nat.mul_le_mul_right (2 ^ w) (Bool.toNat_le (f (Fin.last w))); simpa using this
      rw [Nat.pow_succ]; omega
  have testBit_sum : ∀ (w : Nat) (f : Fin w → Bool) (k : Nat),
      (∑ j < w, (f j).toNat * 2 ^ j.val).testBit k = if h : k < w then f ⟨k, h⟩ else false := by
    have testBit_toNat : ∀ (b : Bool) (k : Nat), b.toNat.testBit k = (k == 0 && b) := by
      intro b k
      cases b <;> cases k <;> simp [Nat.testBit_zero] <;>
        exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
    intro w
    induction w with
    | zero => simp
    | succ w ih =>
      intro f k
      rw [List.ofFn_succ_last, List.sum_append]
      simp only [Fin.val_castSucc, Fin.val_last, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (sum_lt w _), ih,
        testBit_toNat]
      by_cases h : k < w
      · simp [h, show k < w + 1 by omega]
      · by_cases h' : k = w
        · subst h'; simp; rfl
        · simp [h, show ¬ k < w + 1 by omega]; omega
  have bits_bytes : ∀ {ℓ : Nat} (b : Vector Bool (8 * ℓ)), BytesToBits (BitsToBytes b) = b := by
    intro ℓ b
    ext k hk
    simp only [BytesToBits, BitsToBytes, Vector.getElem_ofFn, UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (sum_lt 8 _), testBit_sum, dite_eq_left (Nat.mod_lt _ (by decide))]
    congr 1
    exact Nat.div_add_mod k 8
  have bytes_bits : ∀ {ℓ : Nat} (B : Vector UInt8 ℓ), BitsToBytes (BytesToBits B) = B := by
    intro ℓ B
    ext i hi
    apply UInt8.toNat_inj.mp
    simp only [BytesToBits, BitsToBytes, Vector.getElem_ofFn, UInt8.toNat_ofNat']
    have h1 (j : Fin 8) : (8 * i + j) / 8 = i := by omega
    have h2 (j : Fin 8) : (8 * i + j) % 8 = j := by omega
    rw [sum_testBit 8 _ B[i].toNat (fun j => by simp only [h1, h2]), Nat.mod_mod,
      Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
  refine ⟨fun F => ?_, fun B => ?_⟩
  · apply Vector.ext
    intro i hi
    apply Fin.ext
    simp only [ByteDecode, ByteEncode, bits_bytes, Vector.getElem_ofFn]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have := (F[i]).isLt
      simp at this ⊢ <;> omega
    have h1 (j : Fin d) : (i * d + j) / d = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have h2 (j : Fin d) : (i * d + j) % d = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [sum_testBit d _ F[i].val (fun j => by simp only [h1, h2]), Nat.mod_mod,
      Nat.mod_eq_of_lt (F[i]).isLt]
  · refine (congrArg BitsToBytes ?_).trans (bytes_bits B)
    apply Vector.ext
    intro k hk
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at hk
      · exact h
    simp only [ByteDecode, Vector.getElem_ofFn]
    rw [Nat.testBit_mod_two_pow, testBit_sum, dite_eq_left (Nat.mod_lt _ hd)]
    simp only [Nat.mod_lt _ hd, decide_true, Bool.true_and]
    congr 1
    exact Nat.div_add_mod' k d

/-- Decompression followed by compression gives back the input. -/
public theorem Compress_Decompress (d : Fin 12) (y : Fin (2 ^ d.val)) :
    Compress d (Decompress d y) = y := by
  have hD : 2 ^ d.val ≤ 2048 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show d.val ≤ 11 by omega)
    simpa using this
  have hD0 : 0 < 2 ^ d.val := Nat.two_pow_pos _
  have hy := y.isLt
  obtain ⟨h1, h2⟩ : 2 * 2 ^ d.val * roundedDiv (3329 * y.val) (2 ^ d.val)
        ≤ 2 * (3329 * y.val) + 2 ^ d.val
      ∧ 2 * (3329 * y.val) + 2 ^ d.val
        < 2 * 2 ^ d.val * (roundedDiv (3329 * y.val) (2 ^ d.val) + 1) := by
    unfold roundedDiv
    constructor
    · rw [Nat.mul_comm (2 * _)]; exact Nat.div_mul_le_self _ _
    · rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 * _)]; exact Nat.lt_div_mul_add (by omega)
  apply Fin.ext
  simp only [Compress, Decompress, Fin.val_ofNat]
  unfold q
  generalize roundedDiv (3329 * y.val) (2 ^ d.val) = x at h1 h2 ⊢
  generalize 2 ^ d.val = D at *
  have m1 : 2 * D * x = 2 * (D * x) := Nat.mul_assoc _ _ _
  have m2 : 2 * D * (x + 1) = 2 * (D * x) + 2 * D := by rw [Nat.mul_add, m1]; omega
  have hx : x < 3329 := by
    apply Nat.lt_of_not_le
    intro hx
    have := Nat.mul_le_mul_left D hx
    omega
  rw [Nat.mod_eq_of_lt hx]
  unfold roundedDiv
  rw [Nat.mod_eq_of_lt (by omega : (2 * (D * x) + 3329) / (2 * 3329) < D)]
  omega

/-- Bytes after `C` only add values after those of `C`. -/
theorem accepted_prefix : ∀ C D : List UInt8, accepted C <+: accepted (C ++ D)
  | _ :: _ :: _ :: C, D => by
    simpa only [List.cons_append, accepted, List.append_assoc, List.prefix_append_right_inj]
      using accepted_prefix C D
  | [], _ | [_], _ | [_, _], _ => List.nil_prefix

/-- The values accepted from fewer bytes of the XOF's output come first. -/
theorem accepted_XOF_prefix (B : Vector UInt8 34) {N M : Nat} (h : N ≤ M) :
    accepted (XOF B (3 * N)) <+: accepted (XOF B (3 * M)) := by
  have e : XOF B (3 * N) = (XOF B (3 * M)).take (3 * N) := (SHAKE_prefix B.toList (by omega)).1
  have := accepted_prefix (XOF B (3 * N)) ((XOF B (3 * M)).drop (3 * N))
  rwa [e, List.take_append_drop, ← e] at this

/-- The loop ends if some number of bytes gives 256 values. -/
theorem SampleNTTFrom_isSome {B : Vector UInt8 34} {M : Nat}
    (hM : 256 ≤ (accepted (XOF B (3 * M))).length) (N : Nat) (hN : 0 < N) :
    (SampleNTTFrom B N).isSome := by
  rw [SampleNTTFrom.eq_1]
  split
  · rfl
  · rename_i h
    have : N < M := Nat.lt_of_not_le fun hle =>
      h (Nat.le_trans hM (accepted_XOF_prefix B hle).length_le)
    exact SampleNTTFrom_isSome hM (2 * N) (by omega)
termination_by M - N

/-- `SampleNTT B` is the first 256 values accepted from any XOF output that gives 256 of them. -/
public theorem SampleNTT_eq (B : Vector UInt8 34) (N : Nat)
    (h : 256 ≤ (accepted (XOF B (3 * N))).length) :
    SampleNTT B = some (Vector.ofFn fun j =>
      (accepted (XOF B (3 * N)))[j.val]'(by have := j.isLt; omega)) := by
  have hs := SampleNTTFrom.partial_correctness B
    (fun _ v => ∃ M, ∃ hM : 256 ≤ (accepted (XOF B (3 * M))).length,
      v = Vector.ofFn fun j => (accepted (XOF B (3 * M)))[j.val]'(by have := j.isLt; omega))
    (fun _ ih M v hv => by
      dsimp only at hv
      split at hv
      · exact ⟨M, ‹_›, (Option.some.inj hv).symm⟩
      · exact ih _ _ hv)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (SampleNTTFrom_isSome h 1 (by decide))
  obtain ⟨M, hM, rfl⟩ := hs 1 v hv
  rw [SampleNTT, hv, Option.some.injEq]
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn]
  rcases Nat.le_total M N with hle | hle
  · exact (accepted_XOF_prefix B hle).getElem (by omega)
  · exact ((accepted_XOF_prefix B hle).getElem (by omega)).symm

/-! ## Examples -/

open Spec.Sha3 Spec.Notation

example : subarray (#v[1, 2, 3, 4, 5] : Vector Nat 5) 1 3 (by decide) = #v[2, 3, 4]
    ∧ blocks (m := 2) (k := 3) #v[1, 2, 3, 4, 5, 6] = #v[#v[1, 2], #v[3, 4], #v[5, 6]]
    ∧ flattenBlocks #v[#v[1, 2], #v[3, 4], #v[5, 6]] = (#v[1, 2, 3, 4, 5, 6] : Vector Nat 6) := by
  decide +kernel

-- §4.2.1: the bits 11010001 are the byte 139.
example : BitsToBytes (ℓ := 1) #v[true, true, false, true, false, false, false, true] = #v[139]
    ∧ BytesToBits #v[(139 : UInt8)] = #v[true, true, false, true, false, false, false, true] := by
  decide

-- Appendix A: `ζ^BitRev₇(i)` for `i = 0, …, 127`.
example : (List.ofFn fun i : Fin 128 => (ζ ^ (BitRev7 i).val).val) = [
    1, 1729, 2580, 3289, 2642, 630, 1897, 848, 1062, 1919, 193, 797, 2786, 3260, 569, 1746, 296,
    2447, 1339, 1476, 3046, 56, 2240, 1333, 1426, 2094, 535, 2882, 2393, 2879, 1974, 821, 289,
    331, 3253, 1756, 1197, 2304, 2277, 2055, 650, 1977, 2513, 632, 2865, 33, 1320, 1915, 2319,
    1435, 807, 452, 1438, 2868, 1534, 2402, 2647, 2617, 1481, 648, 2474, 3110, 1227, 910, 17,
    2761, 583, 2649, 1637, 723, 2288, 1100, 1409, 2662, 3281, 233, 756, 2156, 3015, 3050, 1703,
    1651, 2789, 1789, 1847, 952, 1461, 2687, 939, 2308, 2437, 2388, 733, 2337, 268, 641, 1584,
    2298, 2037, 3220, 375, 2549, 2090, 1645, 1063, 319, 2773, 757, 2099, 561, 2466, 2594, 2804,
    1092, 403, 1026, 1143, 2150, 2775, 886, 1722, 1212, 1874, 1029, 2110, 2935, 885, 2154] := by
  decide +kernel

-- Appendix A: `ζ^(2BitRev₇(i)+1)` for `i = 0, …, 127`, which the table writes between `−q/2`
-- and `q/2`.
example : (List.ofFn fun i : Fin 128 => ((ζ ^ (2 * (BitRev7 i).val + 1)).val : Int)) = [
    17, -17, 2761, -2761, 583, -583, 2649, -2649, 1637, -1637, 723, -723, 2288, -2288, 1100,
    -1100, 1409, -1409, 2662, -2662, 3281, -3281, 233, -233, 756, -756, 2156, -2156, 3015, -3015,
    3050, -3050, 1703, -1703, 1651, -1651, 2789, -2789, 1789, -1789, 1847, -1847, 952, -952,
    1461, -1461, 2687, -2687, 939, -939, 2308, -2308, 2437, -2437, 2388, -2388, 733, -733, 2337,
    -2337, 268, -268, 641, -641, 1584, -1584, 2298, -2298, 2037, -2037, 3220, -3220, 375, -375,
    2549, -2549, 2090, -2090, 1645, -1645, 1063, -1063, 319, -319, 2773, -2773, 757, -757, 2099,
    -2099, 561, -561, 2466, -2466, 2594, -2594, 2804, -2804, 1092, -1092, 403, -403, 1026, -1026,
    1143, -1143, 2150, -2150, 2775, -2775, 886, -886, 1722, -1722, 1212, -1212, 1874, -1874,
    1029, -1029, 2110, -2110, 2935, -2935, 885, -885, 2154, -2154].map (· % 3329) := by
  decide +kernel

-- Eqs. 4.12 and 4.13 for `f = X²`; the proof rewrites `Vector.ofFn` to `List.ofFn`, as the kernel
-- evaluates an entry of `Vector.ofFn` again at each read.
example :
    let X2 : Rq := Vector.ofFn fun i => if i.val = 2 then 1 else 0
    (NTT X2)[0] = ζ ^ (2 * (BitRev7 0).val + 1) ∧ (NTT X2)[1] = 0
      ∧ (NTT X2)[254] = ζ ^ (2 * (BitRev7 127).val + 1) ∧ (NTT X2)[255] = 0 := by
  simp only [NTT, NTTLayer, Spec.butterflyLayer, Vector.ofFn, ← List.toArray_ofFn]
  decide +kernel

-- `ζ` is a primitive 256-th root of unity, and `3303 = 128⁻¹`.
example : ζ ^ 128 = -1 ∧ ζ ^ 256 = 1 ∧ (3303 : Zq) * 128 = 1 := by decide

example : BitRev7 1 = 64 ∧ BitRev7 3 = 96 ∧ BitRev7 64 = 1 ∧ BitRev7 127 = 127 ∧
    BitRev7 0 = 0 := by decide

-- Halves are rounded up.
example : roundedDiv 5 2 = 3 ∧ roundedDiv 7 3 = 2 ∧ roundedDiv 8 3 = 3 := by decide

-- With `d = 10`, `⌈(2^10 / q) · 3328⌋ = 2^10`, which is `0` modulo `2^10`.
example : Decompress 1 0 = 0 ∧ Decompress 1 1 = 1665 ∧ Compress 1 1665 = 1
    ∧ Compress 1 832 = 0 ∧ Compress 1 833 = 1 ∧ Compress 1 2496 = 1 ∧ Compress 1 2497 = 0
    ∧ Compress 10 3328 = 0 ∧ Compress 10 3327 = 1023 := by
  decide

-- The bytes `0x01 0x23 0x45` as 12-bit values (`BytesToBits B` has 3072 entries).
set_option maxRecDepth 20000 in
example :
    let B : Vector UInt8 384 := Vector.ofFn fun i =>
      if i.val = 0 then 0x01 else if i.val = 1 then 0x23 else if i.val = 2 then 0x45 else 0
    (ByteDecode₁₂ B)[0] = 769 ∧ (ByteDecode₁₂ B)[1] = 1106 ∧ (ByteDecode₁₂ B)[2] = 0 := by
  decide +kernel

-- The values 4095 and `q` are not kept, `q − 1` is, and a last incomplete group gives nothing.
example : accepted [0x01, 0x23, 0x45] = [769, 1106] ∧ accepted [0xff, 0xff, 0xff] = []
    ∧ accepted [0x00, 0x1d, 0xd0] = [3328] ∧ accepted [0x01, 0x23, 0x45, 0x67] = [769, 1106] := by
  decide

-- `η = 2` and the first byte `0b11010111`, so `f[0] = 1` and `f[1] = −1`.
example :
    let f := SamplePolyCBD 2 (Vector.ofFn fun i => if i.val = 0 then 0xd7 else 0)
    f[0] = 1 ∧ f[1] = 3328 ∧ f[2] = 0 := by
  decide +kernel

-- `NTT(X) ×_(T_q) NTT(X) = NTT(X²)`, at the first and the last entry.
example :
    let X : Rq := Vector.ofFn fun i => if i.val = 1 then 1 else 0
    let X2 : Rq := Vector.ofFn fun i => if i.val = 2 then 1 else 0
    (MultiplyNTTs (NTT X) (NTT X))[0] = (NTT X2)[0]
      ∧ (MultiplyNTTs (NTT X) (NTT X))[255] = (NTT X2)[255] := by
  simp only [MultiplyNTTs, NTT, NTTLayer, Spec.butterflyLayer, Vector.ofFn, ← List.toArray_ofFn]
  refine ⟨?_, ?_⟩ <;> decide +kernel

-- `(1 + X)(1 + X) = (1 + γ) + 2X` modulo `X² − γ`.
example : BaseCaseMultiply 1 1 1 1 17 = (18, 2) := by decide

end Spec.Fips203
