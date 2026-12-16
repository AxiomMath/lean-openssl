module

public import Ripemd
import all Block
import all Endian
import all Md5
import all Notation
import all Ripemd
import all Sha2
import all Md5Theorems

/-!
# RIPEMD-160: theorems and examples for `Ripemd.lean`

Sources:
- Examples: Appendix B

The theorems check the tables of Appendix A against their other form in §3.1.
-/

namespace Spec.Ripemd

/-! ## Theorems -/

/-- The permutation ρ of §3.1, item 2. -/
public def ρ (i : Fin 16) : Fin 16 := #v[7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8][i]

/-- The permutation π of §3.1, item 2. -/
public def π (i : Fin 16) : Fin 16 := 9 * i + 5

/-- The shifts of §3.1, item 4, for both lines: the shift of X[w] in round k + 1. -/
public def shift (k : Fin 5) (w : Fin 16) : Fin 32 := #v[
  #v[11, 14, 15, 12,  5,  8,  7,  9, 11, 13, 14, 15,  6,  7,  9,  8],
  #v[12, 13, 11, 15,  6,  9,  9,  7, 12, 15, 11, 13,  7,  8,  7,  7],
  #v[13, 15, 14, 11,  7,  7,  6,  8, 13, 14, 13, 12,  5,  5,  6,  9],
  #v[14, 11, 12, 14,  8,  6,  5,  5, 15, 12, 15, 14,  9,  9,  8,  6],
  #v[15, 12, 13, 13,  9,  5,  8,  6, 14, 11, 12, 11,  8,  6,  5,  5]][k][w]

/-- §3.1, item 2: step j = 16k + i of the left line reads the word ρᵏ(i), and of the right line
the word ρᵏ(π(i)). -/
public theorem r_ρ_π : ∀ j : Fin 80,
    r j = Nat.repeat ρ (j.val / 16) (Fin.ofNat 16 j.val)
      ∧ r' j = Nat.repeat ρ (j.val / 16) (π (Fin.ofNat 16 j.val)) := by
  decide

/-- §3.1, item 4: s(j) and s'(j) are the shifts of the words that step j reads in its round. -/
public theorem s_shift : ∀ j : Fin 80,
    s j = shift (Fin.ofNat 5 (j.val / 16)) (r j) ∧ s' j = shift (Fin.ofNat 5 (j.val / 16)) (r' j) := by
  decide

/-- §3.1, item 5: K(j) for 16 ≤ j is the integer part of 2³⁰ · √p, for p = 2, 3, 5, 7. -/
public theorem K_squareRoots : ∀ x ∈ [(2, K 16), (3, K 32), (5, K 48), (7, K 64)],
    x.2.toNat ^ 2 ≤ 2 ^ 60 * x.1 ∧ 2 ^ 60 * x.1 < (x.2.toNat + 1) ^ 2 := by
  decide

/-- §3.1, item 5: K'(j) for j ≤ 63 is the integer part of 2³⁰ · ∛p, for p = 2, 3, 5, 7. -/
public theorem K'_cubeRoots : ∀ x ∈ [(2, K' 0), (3, K' 16), (5, K' 32), (7, K' 48)],
    x.2.toNat ^ 3 ≤ 2 ^ 90 * x.1 ∧ 2 ^ 90 * x.1 < (x.2.toNat + 1) ^ 3 := by
  decide

/-! ## Examples -/

open Spec.Block (vectorChunks)
open Spec.Notation

-- Appendix B, except one million "a"s (too many for the kernel).
example : digest [] =
      #v[0x9c, 0x11, 0x85, 0xa5, 0xc5, 0xe9, 0xfc, 0x54, 0x61, 0x28,
       0x08, 0x97, 0x7e, 0xe8, 0xf5, 0x48, 0xb2, 0x25, 0x8d, 0x31]
    ∧ digest "a".toUTF8.toList =
      #v[0x0b, 0xdc, 0x9d, 0x2d, 0x25, 0x6b, 0x3e, 0xe9, 0xda, 0xae,
       0x34, 0x7b, 0xe6, 0xf4, 0xdc, 0x83, 0x5a, 0x46, 0x7f, 0xfe]
    ∧ digest "abc".toUTF8.toList =
      #v[0x8e, 0xb2, 0x08, 0xf7, 0xe0, 0x5d, 0x98, 0x7a, 0x9b, 0x04,
       0x4a, 0x8e, 0x98, 0xc6, 0xb0, 0x87, 0xf1, 0x5a, 0x0b, 0xfc]
    ∧ digest "message digest".toUTF8.toList =
      #v[0x5d, 0x06, 0x89, 0xef, 0x49, 0xd2, 0xfa, 0xe5, 0x72, 0xb8,
       0x81, 0xb1, 0x23, 0xa8, 0x5f, 0xfa, 0x21, 0x59, 0x5f, 0x36]
    ∧ digest "abcdefghijklmnopqrstuvwxyz".toUTF8.toList =
      #v[0xf7, 0x1c, 0x27, 0x10, 0x9c, 0x69, 0x2c, 0x1b, 0x56, 0xbb,
       0xdc, 0xeb, 0x5b, 0x9d, 0x28, 0x65, 0xb3, 0x70, 0x8d, 0xbc]
    ∧ digest "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8.toList =
      #v[0x12, 0xa0, 0x53, 0x38, 0x4a, 0x9c, 0x0c, 0x88, 0xe4, 0x05,
       0xa0, 0x6c, 0x27, 0xdc, 0xf4, 0x9a, 0xda, 0x62, 0xeb, 0x2b]
    ∧ digest "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789".toUTF8.toList =
      #v[0xb0, 0xe2, 0x0b, 0x6e, 0x31, 0x16, 0x64, 0x02, 0x86, 0xed,
       0x3a, 0x87, 0xa5, 0x71, 0x30, 0x79, 0xb2, 0x1f, 0x51, 0x89]
    ∧ digest ("1234567890123456789012345678901234567890123456789012345678901234567"
        ++ "8901234567890").toUTF8.toList =
      #v[0x9b, 0x75, 0x2e, 0x45, 0x57, 0x3d, 0x4b, 0x39, 0xf4, 0xdb,
       0xd3, 0x32, 0x3c, 0xab, 0x82, 0xbf, 0x63, 0x32, 0x6b, 0xfb] := by
  simp only [String.toUTF8_eq_toByteArray]; decide +kernel

-- The bitwise conditionals ("mux") of rounds 2 and 4.
example : f 16 0xFFFF0000 0x12345678 0x9ABCDEF0 = 0x1234DEF0
    ∧ f 48 0x12345678 0x9ABCDEF0 0xFFFF0000 = 0x1234DEF0 := by
  decide

-- The right line's `79 - j` does not wrap around in `Fin 80`.
example : ∀ j : Fin 80, (79 - j).val = 79 - j.val := by decide

end Spec.Ripemd
