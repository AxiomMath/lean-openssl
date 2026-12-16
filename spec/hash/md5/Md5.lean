module

public import Block
public import Endian
public import EndianTheorems
public import Notation
public import Sha2
public import HashFunction
import all Endian
import all Block
import all Sha2

/-!
# MD5

Sources: [RFC 1321](https://www.rfc-editor.org/rfc/rfc1321), updated by
[RFC 6151](https://www.rfc-editor.org/rfc/rfc6151) (MD5 is not collision resistant):
- `padTail`, `pad`: [§3.1](https://www.rfc-editor.org/rfc/rfc1321#section-3.1) and
  [§3.2](https://www.rfc-editor.org/rfc/rfc1321#section-3.2), on byte strings
- `Buffer`, `initialBuffer`: [§3.3](https://www.rfc-editor.org/rfc/rfc1321#section-3.3)
- `F`, `G`, `H`, `I`, `T`, `Operation`, `round1` … `round4`, `processBlock`, `blockWords`:
  [§3.4](https://www.rfc-editor.org/rfc/rfc1321#section-3.4); the bytes of a word are in the
  order of [§2](https://www.rfc-editor.org/rfc/rfc1321#section-2)
- `output`: [§3.5](https://www.rfc-editor.org/rfc/rfc1321#section-3.5)
- `digest`: [§3](https://www.rfc-editor.org/rfc/rfc1321#section-3)
- `hashFunction`: the blocks of 16 words of [§3.4](https://www.rfc-editor.org/rfc/rfc1321#section-3.4)
  (64 bytes) and the 128-bit output of [§3.5](https://www.rfc-editor.org/rfc/rfc1321#section-3.5)

RFC 1321's `XY`, `X v Y`, `not(X)` and `X <<< s` are `X &&& Y`, `X ||| Y`, `~~~X` and `ROTL^s X`.
-/

namespace Spec.Md5

open Spec.Block (chunks vectorChunks)
open Spec.Notation

/-- The "1" bit, the "0" bits, and the low-order 64 bits of the length in bits, low-order byte
first. -/
public def padTail (len : Nat) : List UInt8 :=
  [Spec.Sha.oneBitByte] ‖ List.replicate (Spec.Sha.zeroCount 64 len) 0
    ‖ Spec.Endian.leFixedBytes 8 (Fin.ofNat (UInt8.size ^ 8) (8 * len))

public def pad (msg : List UInt8) : List UInt8 := msg ‖ padTail msg.length

structure Buffer where
  A : UInt32
  B : UInt32
  C : UInt32
  D : UInt32
  deriving DecidableEq, Repr

/-- The RFC gives the words as bytes, low-order byte first. -/
def initialBuffer : Buffer :=
  let word (bytes : List UInt8) := UInt32.ofNat (Spec.Endian.leValue bytes)
  ⟨word [0x01, 0x23, 0x45, 0x67], word [0x89, 0xab, 0xcd, 0xef],
   word [0xfe, 0xdc, 0xba, 0x98], word [0x76, 0x54, 0x32, 0x10]⟩

inductive Register where
  | A | B | C | D
  deriving DecidableEq, Repr

def Buffer.get (buf : Buffer) : Register → UInt32
  | .A => buf.A
  | .B => buf.B
  | .C => buf.C
  | .D => buf.D

def Buffer.set (buf : Buffer) : Register → UInt32 → Buffer
  | .A, v => { buf with A := v }
  | .B, v => { buf with B := v }
  | .C, v => { buf with C := v }
  | .D, v => { buf with D := v }

def F (X Y Z : UInt32) : UInt32 := (X &&& Y) ||| (~~~X &&& Z)

def G (X Y Z : UInt32) : UInt32 := (X &&& Z) ||| (Y &&& ~~~Z)

def H (X Y Z : UInt32) : UInt32 := X ⊕ Y ⊕ Z

def I (X Y Z : UInt32) : UInt32 := Y ⊕ (X ||| ~~~Z)

/-- The table T[1 ... 64] of the appendix (§A.3), from 0: the RFC's T[i] is `T[i - 1]`. -/
public def T : Vector UInt32 64 := #v[
  0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
  0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
  0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
  0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
  0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
  0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
  0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
  0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391]

/-- The operation `[abcd k s i]`. -/
structure Operation where
  a : Register
  b : Register
  c : Register
  d : Register
  k : Fin 16
  s : Fin 32
  i : Nat
  one_le_i : 1 ≤ i := by decide
  i_le_64 : i ≤ 64 := by decide

/-- T[i]. -/
def Operation.t (op : Operation) : UInt32 :=
  T[op.i - 1]'(by have := op.one_le_i; have := op.i_le_64; omega)

open Lean in
/-- `[abcd k s i]` as the RFC writes it, for example `[DABC 1 12 2]`. -/
scoped macro "[" r:ident k:num s:num i:num "]" : term => do
  let regs ← r.getId.toString.toList.mapM fun
    | 'A' => `(Register.A) | 'B' => `(Register.B) | 'C' => `(Register.C) | 'D' => `(Register.D)
    | _ => Macro.throwErrorAt r "expected the registers A, B, C, D"
  match regs with
  | [a, b, c, d] =>
    `(({ a := $a, b := $b, c := $c, d := $d, k := $k, s := $s, i := $i } : Operation))
  | _ => Macro.throwErrorAt r "expected four registers"

def Operation.run (f : UInt32 → UInt32 → UInt32 → UInt32) (X : Vector UInt32 16) (buf : Buffer)
    (op : Operation) : Buffer :=
  let a := buf.get op.a
  let b := buf.get op.b
  let c := buf.get op.c
  let d := buf.get op.d
  buf.set op.a (b + ROTL^op.s (a + f b c d + X[op.k] + op.t))

/-- Round 1, with F. -/
def round1 : List Operation := [
  [ABCD  0  7  1], [DABC  1 12  2], [CDAB  2 17  3], [BCDA  3 22  4],
  [ABCD  4  7  5], [DABC  5 12  6], [CDAB  6 17  7], [BCDA  7 22  8],
  [ABCD  8  7  9], [DABC  9 12 10], [CDAB 10 17 11], [BCDA 11 22 12],
  [ABCD 12  7 13], [DABC 13 12 14], [CDAB 14 17 15], [BCDA 15 22 16]]

/-- Round 2, with G. -/
def round2 : List Operation := [
  [ABCD  1  5 17], [DABC  6  9 18], [CDAB 11 14 19], [BCDA  0 20 20],
  [ABCD  5  5 21], [DABC 10  9 22], [CDAB 15 14 23], [BCDA  4 20 24],
  [ABCD  9  5 25], [DABC 14  9 26], [CDAB  3 14 27], [BCDA  8 20 28],
  [ABCD 13  5 29], [DABC  2  9 30], [CDAB  7 14 31], [BCDA 12 20 32]]

/-- Round 3, with H; the RFC writes `[abcd k s t]` here, with `t` for `i`. -/
def round3 : List Operation := [
  [ABCD  5  4 33], [DABC  8 11 34], [CDAB 11 16 35], [BCDA 14 23 36],
  [ABCD  1  4 37], [DABC  4 11 38], [CDAB  7 16 39], [BCDA 10 23 40],
  [ABCD 13  4 41], [DABC  0 11 42], [CDAB  3 16 43], [BCDA  6 23 44],
  [ABCD  9  4 45], [DABC 12 11 46], [CDAB 15 16 47], [BCDA  2 23 48]]

/-- Round 4, with I. -/
def round4 : List Operation := [
  [ABCD  0  6 49], [DABC  7 10 50], [CDAB 14 15 51], [BCDA  5 21 52],
  [ABCD 12  6 53], [DABC  3 10 54], [CDAB 10 15 55], [BCDA  1 21 56],
  [ABCD  8  6 57], [DABC 15 10 58], [CDAB  6 15 59], [BCDA 13 21 60],
  [ABCD  4  6 61], [DABC 11 10 62], [CDAB  2 15 63], [BCDA  9 21 64]]

def processBlock (buf : Buffer) (X : Vector UInt32 16) : Buffer :=
  let AA := buf.A
  let BB := buf.B
  let CC := buf.C
  let DD := buf.D
  let r1 := round1.foldl (Operation.run F X) buf
  let r2 := round2.foldl (Operation.run G X) r1
  let r3 := round3.foldl (Operation.run H X) r2
  let r4 := round4.foldl (Operation.run I X) r3
  ⟨r4.A + AA, r4.B + BB, r4.C + CC, r4.D + DD⟩

/-- The sixteen words of a 64-byte block, low-order byte first. -/
public def blockWords (block : Vector UInt8 64) : Vector UInt32 16 :=
  ⟨(Spec.Endian.leWords32 block.toList (by simp)).toArray, by
    simp [Spec.Endian.leWords32, chunks]⟩

/-- `processBlock` on the bytes of a block. -/
def compress (buf : Buffer) (block : Vector UInt8 64) : Buffer :=
  processBlock buf (blockWords block)

/-- A, B, C, D, each low-order byte first. -/
def output (buf : Buffer) : Vector UInt8 16 :=
  #v[buf.A, buf.B, buf.C, buf.D].flatMap Spec.Endian.leWordBytes32

public def digest (msg : List UInt8) : Vector UInt8 16 :=
  output ((vectorChunks 64 (pad msg) (by
    simp only [pad, padTail, Spec.Sha.zeroCount, List.length_append, List.length_cons,
      List.length_nil, List.length_replicate, Spec.Endian.length_leFixedBytes]
    omega)).foldl compress initialBuffer)

/-- MD5, with its block size of 64 bytes. -/
public abbrev hashFunction : Spec.HashFunction where
  B := 64
  L := 16
  hash := digest
  L_pos := by decide
  L_le_B := by decide

end Spec.Md5
