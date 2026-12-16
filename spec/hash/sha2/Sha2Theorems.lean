module

public import Sha2
import all Sha2
import all Block
import all Endian
import all Notation

/-!
# SHA-2: theorems and examples for `Sha2.lean`

Sources:
- Examples: §5.1.1, and NIST's examples with intermediate values
  ([SHA256.pdf](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf),
  [SHA224.pdf](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA224.pdf),
  [SHA512.pdf](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA512.pdf),
  [SHA384.pdf](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA384.pdf),
  [SHA512_224.pdf](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA512_224.pdf),
  [SHA512_256.pdf](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA512_256.pdf))
-/

namespace Spec.Sha2

/-! ## Where the constants come from

The theorems check the constants of `Sha2.lean` against their definitions in FIPS 180-4.

Sources: [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf):
- `IsPrime`, `primesBelow`, `IsRootFractionBits`: the primes and roots that §4.2.2, §4.2.3 and
  §5.3.3–§5.3.5 take the constants from
- `sha512tIv`: §5.3.6
-/

open Spec.Notation

@[expose] public def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d ∈ List.range p, 2 ≤ d → p % d ≠ 0

public instance (p : Nat) : Decidable (IsPrime p) := inferInstanceAs (Decidable (_ ∧ _))

public def primesBelow (n : Nat) : List Nat := (List.range n).filter fun p => decide (IsPrime p)

/-- `bits` is the first `n` bits of the fractional part of the `k`-th root of `p`. -/
public def IsRootFractionBits (k n p bits : Nat) : Prop :=
  ∃ r, r ^ k ≤ p * 2 ^ (k * n) ∧ p * 2 ^ (k * n) < (r + 1) ^ k ∧ r % 2 ^ n = bits

public def Hash32.toList (H : Hash32) : List UInt32 := [H.a, H.b, H.c, H.d, H.e, H.f, H.g, H.h]

public def Hash64.toList (H : Hash64) : List UInt64 := [H.a, H.b, H.c, H.d, H.e, H.f, H.g, H.h]

/-- The SHA-512/t IV generation function, on the name "SHA-512/t". -/
public def sha512tIv (name : String) : Vector UInt8 64 :=
  let mask : UInt64 := 0xa5a5a5a5a5a5a5a5
  serialize64 (Sha512.finalHashValue
    ⟨sha512Iv.a ⊕ mask, sha512Iv.b ⊕ mask, sha512Iv.c ⊕ mask, sha512Iv.d ⊕ mask,
     sha512Iv.e ⊕ mask, sha512Iv.f ⊕ mask, sha512Iv.g ⊕ mask, sha512Iv.h ⊕ mask⟩
    name.toUTF8.toList)

/-! ## Theorems -/

/-- §5.1.1: with `ℓ = 8 · len`, the "0" bits (seven in `oneBitByte`, eight per zero byte) are
the smallest `k ≥ 0` with `ℓ + 1 + k ≡ 448 mod 512`. -/
public theorem _root_.Spec.Sha.zeroBits_sha256 (len : Nat) :
    (8 * len + 1 + (7 + 8 * Spec.Sha.zeroCount 64 len)) % 512 = 448
      ∧ ∀ k, (8 * len + 1 + k) % 512 = 448 → 7 + 8 * Spec.Sha.zeroCount 64 len ≤ k := by
  unfold Spec.Sha.zeroCount; refine ⟨by omega, fun k hk => by omega⟩

/-- §5.1.2: the "0" bits are the smallest `k ≥ 0` with `ℓ + 1 + k ≡ 896 mod 1024`. -/
public theorem _root_.Spec.Sha.zeroBits_sha512 (len : Nat) :
    (8 * len + 1 + (7 + 8 * Spec.Sha.zeroCount 128 len)) % 1024 = 896
      ∧ ∀ k, (8 * len + 1 + k) % 1024 = 896 → 7 + 8 * Spec.Sha.zeroCount 128 len ≤ k := by
  unfold Spec.Sha.zeroCount; refine ⟨by omega, fun k hk => by omega⟩

/-- §4.2.2: `K[t]` is the first 32 bits of the fractional part of the cube root of the `t`-th
of the first sixty-four primes. -/
public theorem Sha256.K_cubeRoots :
    (primesBelow 312).length = 64
      ∧ ∀ x ∈ (primesBelow 312).zip Sha256.K.toList, IsRootFractionBits 3 32 x.1 x.2.toNat := by
  refine ⟨by decide +kernel, fun x hx => ?_⟩
  have key : ∀ x ∈ (primesBelow 312).zip Sha256.K.toList, ∃ i ∈ List.range 8,
      (i * 2 ^ 32 + x.2.toNat) ^ 3 ≤ x.1 * 2 ^ (3 * 32)
        ∧ x.1 * 2 ^ (3 * 32) < (i * 2 ^ 32 + x.2.toNat + 1) ^ 3 := by
    decide +kernel
  obtain ⟨i, -, hlow, hhigh⟩ := key x hx
  exact ⟨_, hlow, hhigh, by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt x.2.toNat_lt_size⟩

/-- §4.2.3: `K[t]` is the first 64 bits of the fractional part of the cube root of the `t`-th
of the first eighty primes. -/
public theorem Sha512.K_cubeRoots :
    (primesBelow 410).length = 80
      ∧ ∀ x ∈ (primesBelow 410).zip Sha512.K.toList, IsRootFractionBits 3 64 x.1 x.2.toNat := by
  refine ⟨by decide +kernel, fun x hx => ?_⟩
  have key : ∀ x ∈ (primesBelow 410).zip Sha512.K.toList, ∃ i ∈ List.range 8,
      (i * 2 ^ 64 + x.2.toNat) ^ 3 ≤ x.1 * 2 ^ (3 * 64)
        ∧ x.1 * 2 ^ (3 * 64) < (i * 2 ^ 64 + x.2.toNat + 1) ^ 3 := by
    decide +kernel
  obtain ⟨i, -, hlow, hhigh⟩ := key x hx
  exact ⟨_, hlow, hhigh, by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt x.2.toNat_lt_size⟩

/-- §5.3.3: the SHA-256 initial hash value is the first 32 bits of the fractional parts of the
square roots of the first eight primes. -/
public theorem sha256Iv_squareRoots :
    (primesBelow 20).length = 8
      ∧ ∀ x ∈ (primesBelow 20).zip sha256Iv.toList, IsRootFractionBits 2 32 x.1 x.2.toNat := by
  refine ⟨by decide, fun x hx => ?_⟩
  have key : ∀ x ∈ (primesBelow 20).zip sha256Iv.toList, ∃ i ∈ List.range 8,
      (i * 2 ^ 32 + x.2.toNat) ^ 2 ≤ x.1 * 2 ^ (2 * 32)
        ∧ x.1 * 2 ^ (2 * 32) < (i * 2 ^ 32 + x.2.toNat + 1) ^ 2 := by
    decide +kernel
  obtain ⟨i, -, hlow, hhigh⟩ := key x hx
  exact ⟨_, hlow, hhigh, by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt x.2.toNat_lt_size⟩

/-- §5.3.4: the SHA-384 initial hash value is the first 64 bits of the fractional parts of the
square roots of the ninth through sixteenth primes. -/
public theorem sha384Iv_squareRoots :
    ((primesBelow 54).drop 8).length = 8 ∧ (primesBelow 54).length = 16
      ∧ ∀ x ∈ ((primesBelow 54).drop 8).zip sha384Iv.toList,
          IsRootFractionBits 2 64 x.1 x.2.toNat := by
  refine ⟨by decide, by decide, fun x hx => ?_⟩
  have key : ∀ x ∈ ((primesBelow 54).drop 8).zip sha384Iv.toList, ∃ i ∈ List.range 8,
      (i * 2 ^ 64 + x.2.toNat) ^ 2 ≤ x.1 * 2 ^ (2 * 64)
        ∧ x.1 * 2 ^ (2 * 64) < (i * 2 ^ 64 + x.2.toNat + 1) ^ 2 := by
    decide +kernel
  obtain ⟨i, -, hlow, hhigh⟩ := key x hx
  exact ⟨_, hlow, hhigh, by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt x.2.toNat_lt_size⟩

/-- §5.3.5: the SHA-512 initial hash value is the first 64 bits of the fractional parts of the
square roots of the first eight primes. -/
public theorem sha512Iv_squareRoots :
    (primesBelow 20).length = 8
      ∧ ∀ x ∈ (primesBelow 20).zip sha512Iv.toList, IsRootFractionBits 2 64 x.1 x.2.toNat := by
  refine ⟨by decide, fun x hx => ?_⟩
  have key : ∀ x ∈ (primesBelow 20).zip sha512Iv.toList, ∃ i ∈ List.range 8,
      (i * 2 ^ 64 + x.2.toNat) ^ 2 ≤ x.1 * 2 ^ (2 * 64)
        ∧ x.1 * 2 ^ (2 * 64) < (i * 2 ^ 64 + x.2.toNat + 1) ^ 2 := by
    decide +kernel
  obtain ⟨i, -, hlow, hhigh⟩ := key x hx
  exact ⟨_, hlow, hhigh, by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt x.2.toNat_lt_size⟩

/-- The SHA-224 initial hash value (§5.3.2, given without a source) is the low halves of the
SHA-384 one. -/
public theorem sha224Iv_eq_low_sha384Iv : sha224Iv.toList = sha384Iv.toList.map UInt64.toUInt32 := by
  decide

/-- §5.3.6.1: the SHA-512/224 initial hash value is the IV generation function's. -/
public theorem sha512_224Iv_generated : sha512tIv "SHA-512/224" = serialize64 sha512_224Iv := by
  unfold sha512tIv; simp only [String.toUTF8_eq_toByteArray]; decide +kernel

/-- §5.3.6.2: the SHA-512/256 initial hash value is the IV generation function's. -/
public theorem sha512_256Iv_generated : sha512tIv "SHA-512/256" = serialize64 sha512_256Iv := by
  unfold sha512tIv; simp only [String.toUTF8_eq_toByteArray]; decide +kernel

/-! ## Examples -/

open Spec.Block (chunks vectorChunks)
open Spec.Notation

-- §5.1.1: "abc" padded, bit by bit.
example : ([0x61, 0x62, 0x63] ++ Spec.Sha.padTail 64 3).flatMap
        (fun (byte : UInt8) => Spec.Endian.toBitsMSB 8 ⟨byte.toNat, byte.toNat_lt_size⟩)
      = [false, true, true, false, false, false, false, true,
         false, true, true, false, false, false, true, false,
         false, true, true, false, false, false, true, true]
        ++ [true] ++ List.replicate 423 false ++ Spec.Endian.toBitsMSB 64 24 := by
  decide +kernel

-- "abc" (SHA256.pdf, SHA224.pdf).
example : sha256 [0x61, 0x62, 0x63] =
      #v[0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22,
       0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00,
       0x15, 0xad]
    ∧ sha224 [0x61, 0x62, 0x63] =
      #v[0x23, 0x09, 0x7d, 0x22, 0x34, 0x05, 0xd8, 0x22, 0x86, 0x42, 0xa4, 0x77, 0xbd, 0xa2, 0x55,
       0xb3, 0x2a, 0xad, 0xbc, 0xe4, 0xbd, 0xa0, 0xb3, 0xf7, 0xe3, 0x6c, 0x9d, 0xa7] := by
  decide +kernel

-- "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" (SHA256.pdf): 448 bits, two
-- blocks when padded.
example : sha256
      [0x61, 0x62, 0x63, 0x64, 0x62, 0x63, 0x64, 0x65, 0x63, 0x64, 0x65, 0x66, 0x64, 0x65,
       0x66, 0x67, 0x65, 0x66, 0x67, 0x68, 0x66, 0x67, 0x68, 0x69, 0x67, 0x68, 0x69, 0x6a,
       0x68, 0x69, 0x6a, 0x6b, 0x69, 0x6a, 0x6b, 0x6c, 0x6a, 0x6b, 0x6c, 0x6d, 0x6b, 0x6c,
       0x6d, 0x6e, 0x6c, 0x6d, 0x6e, 0x6f, 0x6d, 0x6e, 0x6f, 0x70, 0x6e, 0x6f, 0x70, 0x71] =
    #v[0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60,
     0x39, 0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb,
     0x06, 0xc1] := by
  decide +kernel

-- "abc" (SHA512.pdf, SHA384.pdf, SHA512_224.pdf, SHA512_256.pdf).
example : sha512 [0x61, 0x62, 0x63] =
      #v[0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba, 0xcc, 0x41, 0x73, 0x49, 0xae, 0x20, 0x41,
       0x31, 0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9, 0x7e, 0xa2, 0x0a, 0x9e, 0xee, 0xe6, 0x4b, 0x55,
       0xd3, 0x9a, 0x21, 0x92, 0x99, 0x2a, 0x27, 0x4f, 0xc1, 0xa8, 0x36, 0xba, 0x3c, 0x23, 0xa3,
       0xfe, 0xeb, 0xbd, 0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8, 0x0e, 0x2a, 0x9a, 0xc9, 0x4f,
       0xa5, 0x4c, 0xa4, 0x9f]
    ∧ sha384 [0x61, 0x62, 0x63] =
      #v[0xcb, 0x00, 0x75, 0x3f, 0x45, 0xa3, 0x5e, 0x8b, 0xb5, 0xa0, 0x3d, 0x69, 0x9a, 0xc6, 0x50,
       0x07, 0x27, 0x2c, 0x32, 0xab, 0x0e, 0xde, 0xd1, 0x63, 0x1a, 0x8b, 0x60, 0x5a, 0x43, 0xff,
       0x5b, 0xed, 0x80, 0x86, 0x07, 0x2b, 0xa1, 0xe7, 0xcc, 0x23, 0x58, 0xba, 0xec, 0xa1, 0x34,
       0xc8, 0x25, 0xa7]
    ∧ sha512_224 [0x61, 0x62, 0x63] =
      #v[0x46, 0x34, 0x27, 0x0f, 0x70, 0x7b, 0x6a, 0x54, 0xda, 0xae, 0x75, 0x30, 0x46, 0x08, 0x42,
       0xe2, 0x0e, 0x37, 0xed, 0x26, 0x5c, 0xee, 0xe9, 0xa4, 0x3e, 0x89, 0x24, 0xaa]
    ∧ sha512_256 [0x61, 0x62, 0x63] =
      #v[0x53, 0x04, 0x8e, 0x26, 0x81, 0x94, 0x1e, 0xf9, 0x9b, 0x2e, 0x29, 0xb7, 0x6b, 0x4c, 0x7d,
       0xab, 0xe4, 0xc2, 0xd0, 0xc6, 0x34, 0xfc, 0x6d, 0x46, 0xe0, 0xe2, 0xf1, 0x31, 0x07, 0xe7,
       0xaf, 0x23] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

-- Figure 1, in bits.
example : [Variant.sha224, .sha256, .sha384, .sha512, .sha512_224, .sha512_256].map
      (fun v => (8 * blockLen v, 8 * digestLen v))
    = [(512, 224), (512, 256), (1024, 384), (1024, 512), (1024, 224), (1024, 256)] := by
  decide

-- The empty message; 55 bytes leave just room for the padding, 56 bytes do not.
example : Spec.Sha.padTail 64 0 = [0x80] ++ List.replicate 63 0
    ∧ (Spec.Sha.padTail 64 55).length = 9 ∧ (Spec.Sha.padTail 64 56).length = 72
    ∧ (Spec.Sha.padTail 128 111).length = 17 ∧ (Spec.Sha.padTail 128 112).length = 144 := by
  decide +kernel

-- The first primes, and √2 = 1.0110 1010 0000 1001 1110 0110 0110 0111…₂.
example : primesBelow 20 = [2, 3, 5, 7, 11, 13, 17, 19] := by decide
example : IsRootFractionBits 2 32 2 0x6a09e667 :=
  ⟨0x16a09e667, by decide, by decide, by decide⟩

end Spec.Sha2
