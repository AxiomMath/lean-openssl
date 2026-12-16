module

public import X25519
public import ByteTheorems
import all Curve25519Theorems
import all Byte
import all Curve25519
import all Endian
import all X25519

/-!
# X25519: theorems and examples for `X25519.lean`

Sources:
- Examples: [§5.2](https://www.rfc-editor.org/rfc/rfc7748#section-5.2) and §6.1, with the decoded
  u-coordinates of [erratum 5028](https://www.rfc-editor.org/errata/eid5028)
-/

namespace Spec.X25519

open Spec.Curve25519
open Spec.Endian

/-! ## Theorems -/

/-- `decodeUCoordinate` reads back what `encodeUCoordinate` writes. -/
public theorem decodeUCoordinate_encodeUCoordinate (u : FieldElement) :
    decodeUCoordinate (encodeUCoordinate u) = u := by
  have hv : decodeLittleEndian (encodeUCoordinate u) = u.val := by
    simp [decodeLittleEndian, encodeUCoordinate, leValue_leFixedBytes]
  rw [decodeUCoordinate, hv, Nat.mod_eq_of_lt (Nat.lt_trans u.val_lt (by decide)),
    FieldElement.natCast_val]

/-- `encodeUCoordinate` writes back exactly the canonical inputs: those with a value below `p`. -/
public theorem encodeUCoordinate_decodeUCoordinate (b : Vector UInt8 32) :
    encodeUCoordinate (decodeUCoordinate b) = b ↔ decodeLittleEndian b < p := by
  constructor
  · intro h
    have hv : decodeLittleEndian (encodeUCoordinate (decodeUCoordinate b))
        = (decodeUCoordinate b).val := by
      simp [decodeLittleEndian, encodeUCoordinate, leValue_leFixedBytes]
    rw [← h, hv]
    exact FieldElement.val_lt _
  · intro h
    have hv : (decodeUCoordinate b).val = decodeLittleEndian b := by
      rw [decodeUCoordinate, FieldElement.val_natCast,
        Nat.mod_eq_of_lt (Nat.lt_trans h (by decide)), Nat.mod_eq_of_lt h]
    apply Vector.toList_inj.1
    show leFixedBytes 32 _ = _
    rw [← leFixedBytes_leValue b.toList]
    exact leFixedBytes_congr (by simp) _ _ hv

/-- The scalar is `2^254` plus eight times a value below `2^251`. -/
public theorem decodeScalar25519_eq (k : Vector UInt8 32) :
    ∃ m, m < 2 ^ 251 ∧ decodeScalar25519 k = 2 ^ 254 + 8 * m := by
  have hends : ∀ u : Vector UInt8 32, ∃ M, M < 2 ^ 240 ∧
      decodeLittleEndian u = u[0].toNat + 2 ^ 8 * M + 2 ^ 248 * u[31].toNat := by
    intro u
    have happend : ∀ a b : List UInt8,
        leValue (a ++ b) = leValue a + UInt8.size ^ a.length * leValue b := by
      intro a b
      induction a with
      | nil => simp [leValue]
      | cons x a ih =>
        rw [List.cons_append, leValue, leValue, ih, List.length_cons, Nat.pow_succ',
          Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have hlast : u.toList = u.toList.take 31 ++ [u[31]] := by
      have h := List.take_append_drop 31 u.toList
      rw [List.drop_eq_getElem_cons (by simp), List.drop_eq_nil_of_le (by simp)] at h
      simp at h
      exact h.symm
    have hl : (u.toList.take 31).length = 31 := by simp
    have h0 : u.toList.take 31 = u[0] :: (u.toList.take 31).tail := by
      cases h : u.toList.take 31 with
      | nil => simp at h
      | cons a t =>
        have := congrArg (·[0]?) h
        simp at this
        simp [this]
    refine ⟨leValue (u.toList.take 31).tail, ?_, ?_⟩
    · have := leValue_lt (u.toList.take 31).tail; simp at this; exact this
    · rw [decodeLittleEndian, hlast, happend, hl, h0]
      simp [leValue, UInt8.size]
  obtain ⟨M, hM, h⟩ := hends (clamp k)
  have e0 : (clamp k)[0] = k[0] &&& 248 := by simp [clamp]
  have e31 : (clamp k)[31] = (k[31] &&& 127) ||| 64 := by simp [clamp]
  have b0 := of_decide_eq_true (Spec.Byte.of_all_bytes
    (p := fun b => decide ((b &&& 248).toNat % 8 = 0)) (by decide +kernel) k[0])
  have c1 := of_decide_eq_true (Spec.Byte.of_all_bytes
    (p := fun c => decide (64 ≤ ((c &&& 127) ||| 64).toNat)) (by decide +kernel) k[31])
  have c2 := of_decide_eq_true (Spec.Byte.of_all_bytes
    (p := fun c => decide (((c &&& 127) ||| 64).toNat < 128)) (by decide +kernel) k[31])
  have hb := (k[0] &&& 248).toNat_lt
  rw [decodeScalar25519, h, e0, e31]
  generalize (k[0] &&& 248).toNat = x at *
  generalize ((k[31] &&& 127) ||| 64).toNat = y at *
  exact ⟨(x + 2 ^ 8 * M + 2 ^ 248 * y - 2 ^ 254) / 8, by omega, by omega⟩

/-! ## Examples -/

-- §5.2's first vector: the scalar and the u-coordinate as numbers, and the output.
example :
    let k : Vector UInt8 32 :=
      #v[0xa5, 0x46, 0xe3, 0x6b, 0xf0, 0x52, 0x7c, 0x9d, 0x3b, 0x16, 0x15, 0x4b,
        0x82, 0x46, 0x5e, 0xdd, 0x62, 0x14, 0x4c, 0x0a, 0xc1, 0xfc, 0x5a, 0x18,
        0x50, 0x6a, 0x22, 0x44, 0xba, 0x44, 0x9a, 0xc4]
    let u : Vector UInt8 32 :=
      #v[0xe6, 0xdb, 0x68, 0x67, 0x58, 0x30, 0x30, 0xdb, 0x35, 0x94, 0xc1, 0xa4,
        0x24, 0xb1, 0x5f, 0x7c, 0x72, 0x66, 0x24, 0xec, 0x26, 0xb3, 0x35, 0x3b,
        0x10, 0xa9, 0x03, 0xa6, 0xd0, 0xab, 0x1c, 0x4c]
    decodeScalar25519 k
        = 31029842492115040904895560451863089656472772604678260265531221036453811406496
      ∧ (decodeUCoordinate u).val
        = 34426434033919594451155107781188821651316167215306631574996226621102155684838
      ∧ X25519 k u
        = #v[0xc3, 0xda, 0x55, 0x37, 0x9d, 0xe9, 0xc6, 0x90, 0x8e, 0x94, 0xea, 0x4d,
          0xf2, 0x8d, 0x08, 0x4f, 0x32, 0xec, 0xcf, 0x03, 0x49, 0x1c, 0x71, 0xf7,
          0x54, 0xb4, 0x07, 0x55, 0x77, 0xa2, 0x85, 0x52] := by
  decide +kernel

-- §5.2's second vector, where the most significant bit of the u-coordinate is set.
example :
    let k : Vector UInt8 32 :=
      #v[0x4b, 0x66, 0xe9, 0xd4, 0xd1, 0xb4, 0x67, 0x3c, 0x5a, 0xd2, 0x26, 0x91,
        0x95, 0x7d, 0x6a, 0xf5, 0xc1, 0x1b, 0x64, 0x21, 0xe0, 0xea, 0x01, 0xd4,
        0x2c, 0xa4, 0x16, 0x9e, 0x79, 0x18, 0xba, 0x0d]
    let u : Vector UInt8 32 :=
      #v[0xe5, 0x21, 0x0f, 0x12, 0x78, 0x68, 0x11, 0xd3, 0xf4, 0xb7, 0x95, 0x9d,
        0x05, 0x38, 0xae, 0x2c, 0x31, 0xdb, 0xe7, 0x10, 0x6f, 0xc0, 0x3c, 0x3e,
        0xfc, 0x4c, 0xd5, 0x49, 0xc7, 0x15, 0xa4, 0x93]
    decodeScalar25519 k
        = 35156891815674817266734212754503633747128614016119564763269015315466259359304
      ∧ (decodeUCoordinate u).val
        = 8883857351183929894090759386610649319417338800022198945255395922347792736741
      ∧ X25519 k u
        = #v[0x95, 0xcb, 0xde, 0x94, 0x76, 0xe8, 0x90, 0x7d, 0x7a, 0xad, 0xe4, 0x5c,
          0xb4, 0xb8, 0x73, 0xf8, 0x8b, 0x59, 0x5a, 0x68, 0x79, 0x9f, 0xa1, 0x52,
          0xe6, 0xf8, 0xf7, 0x64, 0x7a, 0xac, 0x79, 0x57] := by
  decide +kernel

-- §5.2's iterated test after one iteration only, as the kernel is too slow for 1,000 iterations.
example :
    X25519 basePointU basePointU
        = #v[0x42, 0x2c, 0x8e, 0x7a, 0x62, 0x27, 0xd7, 0xbc, 0xa1, 0x35, 0x0b, 0x3e,
          0x2b, 0xb7, 0x27, 0x9f, 0x78, 0x97, 0xb8, 0x7b, 0xb6, 0x85, 0x4b, 0x78,
          0x3c, 0x60, 0xe8, 0x03, 0x11, 0xae, 0x30, 0x79] := by
  decide +kernel

-- §6.1's test vector.
example :
    let a : Vector UInt8 32 :=
      #v[0x77, 0x07, 0x6d, 0x0a, 0x73, 0x18, 0xa5, 0x7d, 0x3c, 0x16, 0xc1, 0x72,
        0x51, 0xb2, 0x66, 0x45, 0xdf, 0x4c, 0x2f, 0x87, 0xeb, 0xc0, 0x99, 0x2a,
        0xb1, 0x77, 0xfb, 0xa5, 0x1d, 0xb9, 0x2c, 0x2a]
    let K_A : Vector UInt8 32 :=
      #v[0x85, 0x20, 0xf0, 0x09, 0x89, 0x30, 0xa7, 0x54, 0x74, 0x8b, 0x7d, 0xdc,
        0xb4, 0x3e, 0xf7, 0x5a, 0x0d, 0xbf, 0x3a, 0x0d, 0x26, 0x38, 0x1a, 0xf4,
        0xeb, 0xa4, 0xa9, 0x8e, 0xaa, 0x9b, 0x4e, 0x6a]
    let b : Vector UInt8 32 :=
      #v[0x5d, 0xab, 0x08, 0x7e, 0x62, 0x4a, 0x8a, 0x4b, 0x79, 0xe1, 0x7f, 0x8b,
        0x83, 0x80, 0x0e, 0xe6, 0x6f, 0x3b, 0xb1, 0x29, 0x26, 0x18, 0xb6, 0xfd,
        0x1c, 0x2f, 0x8b, 0x27, 0xff, 0x88, 0xe0, 0xeb]
    let K_B : Vector UInt8 32 :=
      #v[0xde, 0x9e, 0xdb, 0x7d, 0x7b, 0x7d, 0xc1, 0xb4, 0xd3, 0x5b, 0x61, 0xc2,
        0xec, 0xe4, 0x35, 0x37, 0x3f, 0x83, 0x43, 0xc8, 0x5b, 0x78, 0x67, 0x4d,
        0xad, 0xfc, 0x7e, 0x14, 0x6f, 0x88, 0x2b, 0x4f]
    let K : Vector UInt8 32 :=
      #v[0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1, 0x72, 0x8e, 0x3b, 0xf4,
        0x80, 0x35, 0x0f, 0x25, 0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33,
        0x76, 0xf0, 0x9b, 0x3c, 0x1e, 0x16, 0x17, 0x42]
    publicKey a = K_A ∧ publicKey b = K_B ∧ sharedSecret a K_B = K ∧ sharedSecret b K_A = K
      ∧ isAllZero K = false := by
  decide +kernel

-- `9` is encoded as the byte `9` and 31 zero bytes.
example : basePointU.toList = 9 :: List.replicate 31 0 := by decide +kernel

-- Points of small order give the all-zero `K`: `u = 0` (order two) and `u = 1` (order four).
example : isAllZero (sharedSecret (Vector.replicate 32 0x55) (encodeUCoordinate 0))
    ∧ isAllZero (sharedSecret (Vector.replicate 32 0xaa) (encodeUCoordinate 1)) := by
  decide +kernel

-- The non-canonical `p` decodes to `0`, and 32 bytes `0xff` decode to `2^255 - 1 - p = 18`.
example :
    decodeUCoordinate ⟨(leFixedBytes 32 ⟨p, by decide⟩).toArray, by decide⟩ = 0
      ∧ decodeUCoordinate (Vector.replicate 32 0xff) = 18 := by
  decide +kernel

-- The smallest and the largest scalar.
example : decodeScalar25519 (Vector.replicate 32 0) = 2 ^ 254
    ∧ decodeScalar25519 (Vector.replicate 32 0xff) = 2 ^ 255 - 8 := by decide

example : (486662 - 2) / 4 = 121665 ∧ 4 * a24 = Montgomery.A - 2 := by decide +kernel

-- §5's masked XOR on 64-bit words swaps exactly when `swap` is `1`, as `cswap` does.
example : ∀ swap ∈ [false, true], ∀ x_2 ∈ ([0, 1, 0xffffffffffffffff] : List UInt64),
    ∀ x_3 ∈ ([0, 0x8000000000000] : List UInt64),
    (let dummy := (0 - if swap then 1 else 0) &&& (x_2 ^^^ x_3)
     (x_2 ^^^ dummy, x_3 ^^^ dummy)) = (if swap then (x_3, x_2) else (x_2, x_3)) := by
  decide

end Spec.X25519
