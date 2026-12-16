module

public import Md5
import all Md5
import all Block
import all Endian
import all Notation
import all Sha2

/-!
# MD5: theorems and examples for `Md5.lean`

Sources:
- Examples: [§A.5](https://www.rfc-editor.org/rfc/rfc1321#appendix-A.5)
-/

namespace Spec.Md5

/-! ## Theorems -/

public def factorial (n : Nat) : Nat := ((List.range n).map (· + 1)).prod

/-- The Taylor polynomial of the sine with `n` terms. -/
public def sinTaylor (n : Nat) (x : Rat) : Rat :=
  ((List.range n).map fun j => (-1) ^ j * x ^ (2 * j + 1) / (factorial (2 * j + 1) : Rat)).sum

/-- `t` is the integer part of 4294967296 · |sin(i)|, as by Taylor's theorem |sin(i)| is at most
`E` away from `S`. -/
public def IsSineTableEntry (i t : Nat) : Prop :=
  let S := (sinTaylor 130 i).abs
  let E := (i : Rat) ^ 261 / (factorial 261 : Rat)
  (t : Rat) ≤ 4294967296 * (S - E) ∧ 4294967296 * (S + E) < (t + 1 : Rat)

instance (i t : Nat) : Decidable (IsSineTableEntry i t) := by
  unfold IsSineTableEntry; infer_instance

set_option maxRecDepth 100000 in
/-- §3.4: T[i] is the integer part of 4294967296 · |sin(i)|, for i = 1, …, 64. -/
public theorem T_sine : ∀ j : Fin 64, IsSineTableEntry (j.val + 1) T[j].toNat := by decide +kernel

/-- The padded message is a whole number of 64-byte blocks. -/
public theorem length_pad_mod (msg : List UInt8) : (pad msg).length % 64 = 0 := by
  simp only [pad, padTail, Spec.Sha.zeroCount, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, Spec.Endian.length_leFixedBytes]
  omega

/-! ## Examples -/

open Spec.Block (chunks vectorChunks)
open Spec.Notation

-- §A.5.
example : digest [] =
      #v[0xd4, 0x1d, 0x8c, 0xd9, 0x8f, 0x00, 0xb2, 0x04,
       0xe9, 0x80, 0x09, 0x98, 0xec, 0xf8, 0x42, 0x7e]
    ∧ digest "a".toUTF8.toList =
      #v[0x0c, 0xc1, 0x75, 0xb9, 0xc0, 0xf1, 0xb6, 0xa8,
       0x31, 0xc3, 0x99, 0xe2, 0x69, 0x77, 0x26, 0x61]
    ∧ digest "abc".toUTF8.toList =
      #v[0x90, 0x01, 0x50, 0x98, 0x3c, 0xd2, 0x4f, 0xb0,
       0xd6, 0x96, 0x3f, 0x7d, 0x28, 0xe1, 0x7f, 0x72]
    ∧ digest "message digest".toUTF8.toList =
      #v[0xf9, 0x6b, 0x69, 0x7d, 0x7c, 0xb7, 0x93, 0x8d,
       0x52, 0x5a, 0x2f, 0x31, 0xaa, 0xf1, 0x61, 0xd0]
    ∧ digest "abcdefghijklmnopqrstuvwxyz".toUTF8.toList =
      #v[0xc3, 0xfc, 0xd3, 0xd7, 0x61, 0x92, 0xe4, 0x00,
       0x7d, 0xfb, 0x49, 0x6c, 0xca, 0x67, 0xe1, 0x3b]
    ∧ digest "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789".toUTF8.toList =
      #v[0xd1, 0x74, 0xab, 0x98, 0xd2, 0x77, 0xd9, 0xf5,
       0xa5, 0x61, 0x1c, 0x2c, 0x9f, 0x41, 0x9d, 0x9f]
    ∧ digest ("1234567890123456789012345678901234567890123456789012345678901234567"
        ++ "8901234567890").toUTF8.toList =
      #v[0x57, 0xed, 0xf4, 0xa2, 0x2b, 0xe3, 0xc9, 0x55,
       0xac, 0x49, 0xda, 0x2e, 0x21, 0x07, 0xb6, 0x7a] := by
  simp only [String.toUTF8_eq_toByteArray]; decide +kernel

-- §3.1, §3.2: "abc" padded, bit by bit.
example : (pad [0x61, 0x62, 0x63]).flatMap
        (fun (byte : UInt8) => Spec.Endian.toBitsMSB 8 ⟨byte.toNat, byte.toNat_lt_size⟩)
      = [false, true, true, false, false, false, false, true,
         false, true, true, false, false, false, true, false,
         false, true, true, false, false, false, true, true]
        ++ [true] ++ List.replicate 423 false
        ++ Spec.Endian.toBitsMSB 8 24 ++ List.replicate 56 false := by
  decide +kernel

-- The empty message; 55 bytes leave just room for the padding, 56 bytes do not.
example : padTail 0 = [0x80] ++ List.replicate 63 0
    ∧ (padTail 55).length = 9 ∧ (padTail 56).length = 72 := by
  decide

-- §3.3 and §3.5: the initial buffer as words, and its output as the RFC's bytes.
example : initialBuffer = ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476⟩
    ∧ output initialBuffer = #v[0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef,
        0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54, 0x32, 0x10] := by
  decide

-- §3.4: F is a bitwise conditional.
example : F 0xFFFF0000 0x12345678 0x9ABCDEF0 = 0x1234DEF0 := by decide

-- The rounds use each T[i] once, in order, and each round reads each message word once.
example : (round1 ++ round2 ++ round3 ++ round4).map Operation.i = (List.range 64).map (· + 1)
    ∧ [round1, round2, round3, round4].all fun r =>
        (List.range 16).all fun k => (r.map fun op => op.k.val).count k == 1 := by
  decide

end Spec.Md5
