module

public import Sha2
public import HashFunction
import all Sha2

/-!
# SM3

Sources: SM3 is Dedicated Hash-Function 17 of
[ISO/IEC 10118-3:2018](https://www.iso.org/standard/67116.html), Clause 23, the same algorithm as
the national standard GB/T 32905-2016. The section numbers below are those of GB/T 32905-2016,
which has the clause numbering of GM/T 0004-2012. The English edition of
[GM/T 0004-2012] is free to
read. (draft-sca-cfrg-sm3 has the same algorithm, but it is an expired draft.)
- `iv`: [§4.1](http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf#page=5)
- `T`: [§4.2](http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf#page=5)
- `FF`, `GG`: [§4.3](http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf#page=5)
- `P0`, `P1`: [§4.4](http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf#page=5)
- File: padding: [§5.2](http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf#page=5), on byte strings; it is
  SHA-256's (`Spec.Sha.padTail 64`)
- `expand`: [§5.3.2](http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf#page=6) steps a–b, the words
  W₀, …, W₆₇; the words W'ⱼ of step c are in `CF`
- `round`, `CF`: [§5.3.3](http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf#page=6)
- `sm3`: [§5.3.1](http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf#page=6) and
  [§5.4](http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf#page=7), with the words of `V⁽ⁿ⁾` big-endian
- `hashFunction`: the 512-bit blocks of [§5.3.1](http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf#page=6)
  and the 256-bit hash value of [§5.4](http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf#page=7)

GB/T 32905-2016's `∧`, `∨`, `¬` and `X ⋘ k` are `&&&`, `|||`, `~~~` and `ROTL^k X`.

[GM/T 0004-2012]: http://www.gmbz.org.cn/upload/2018-07-24/1532401392982079739.pdf
-/

namespace Spec.Sm3

open Spec.Block (vectorChunks)
open Spec.Notation
open Spec.Sha2 (Hash32)

/-- The hash value size, in bytes. -/
public abbrev digestLen : Nat := 32

def iv : Hash32 :=
  ⟨0x7380166f, 0x4914b2b9, 0x172442d7, 0xda8a0600,
   0xa96f30bc, 0x163138aa, 0xe38dee4d, 0xb0fb0e4e⟩

def T (j : Fin 64) : UInt32 := if j.val ≤ 15 then 0x79cc4519 else 0x7a879d8a

def FF (j : Fin 64) (X Y Z : UInt32) : UInt32 :=
  if j.val ≤ 15 then X ⊕ Y ⊕ Z else (X &&& Y) ||| (X &&& Z) ||| (Y &&& Z)

def GG (j : Fin 64) (X Y Z : UInt32) : UInt32 :=
  if j.val ≤ 15 then X ⊕ Y ⊕ Z else (X &&& Y) ||| (~~~X &&& Z)

def P0 (X : UInt32) : UInt32 := X ⊕ ROTL^9 X ⊕ ROTL^17 X

def P1 (X : UInt32) : UInt32 := X ⊕ ROTL^15 X ⊕ ROTL^23 X

/-- `expand B n` is W₀, …, W₁₅₊ₙ; the word that step b adds is Wⱼ for `j = n + 16`. -/
def expand (B : Vector UInt32 16) : (n : Nat) → Vector UInt32 (16 + n)
  | 0 => B
  | n + 1 =>
    let W := expand B n
    W.push (P1 (W[n] ⊕ W[n + 7] ⊕ ROTL^15 (W[n + 13])) ⊕ ROTL^7 (W[n + 3]) ⊕ W[n + 10])

/-- One `j` of the loop, on the registers `ABCDEFGH` (`v.a` is `A`). -/
def round (j : Fin 64) (Wj Wj' : UInt32) (v : Hash32) : Hash32 :=
  -- `Fin.ofNat 32 j` is `j mod 32`.
  let SS1 := ROTL^7 (ROTL^12 v.a + v.e + ROTL^(Fin.ofNat 32 j.val) (T j))
  let SS2 := SS1 ⊕ ROTL^12 v.a
  let TT1 := FF j v.a v.b v.c + v.d + SS2 + Wj'
  let TT2 := GG j v.e v.f v.g + v.h + SS1 + Wj
  ⟨TT1, v.a, ROTL^9 v.b, v.c, P0 TT2, v.e, ROTL^19 v.f, v.g⟩

/-- `V⁽ⁱ⁺¹⁾ = CF(V⁽ⁱ⁾, B⁽ⁱ⁾)`, with the words of `B⁽ⁱ⁾` big-endian. -/
def CF (V : Hash32) (B : Vector UInt8 64) : Hash32 :=
  let W := expand (Spec.Sha.blockWords B) 52
  -- `W[j + 4] ⊕ W[j]` is W'ⱼ (§5.3.2 step c).
  let v := (List.finRange 64).foldl (fun v j => round j W[j.val] (W[j.val] ⊕ W[j.val + 4]) v) V
  ⟨v.a ⊕ V.a, v.b ⊕ V.b, v.c ⊕ V.c, v.d ⊕ V.d, v.e ⊕ V.e, v.f ⊕ V.f, v.g ⊕ V.g, v.h ⊕ V.h⟩

/-- The hash value of the message `m`. -/
-- Unspecified in GM/T 0004-2012 §5.1, which takes l < 2^64; OpenSSL's choice for longer messages:
-- it retains the low bits.
public def sm3 (m : List UInt8) : Vector UInt8 digestLen :=
  Spec.Sha2.serialize32 ((vectorChunks 64 (m ++ Spec.Sha.padTail 64 m.length) (by
    simp only [Spec.Sha.padTail, Spec.Sha.zeroCount, Spec.Sha.lengthField, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate, Spec.Endian.length_beFixedBytes]
    omega)).foldl CF iv)

/-- SM3, with its block size of 64 bytes. -/
public abbrev hashFunction : Spec.HashFunction where
  B := 64
  L := digestLen
  hash := sm3
  L_pos := by decide
  L_le_B := by decide

end Spec.Sm3
