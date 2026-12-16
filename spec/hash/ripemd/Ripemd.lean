module

public import Md5Theorems
public import HashFunction

/-!
# RIPEMD-160

Sources: H. Dobbertin, A. Bosselaers, B. Preneel,
[RIPEMD-160: A Strengthened Version of RIPEMD](https://homes.esat.kuleuven.be/~bosselae/ripemd160/pdf/AB-9601/AB-9601.pdf),
18 April 1996 (the corrected version of the paper in Fast Software Encryption, LNCS 1039):
- `f`, `K`, `K'`, `r`, `r'`, `s`, `s'`, `ChainingVariable`, `initialValue`:
  [Appendix A](https://homes.esat.kuleuven.be/~bosselae/ripemd160/pdf/AB-9601/AB-9601.pdf#page=10), "RIPEMD-160: definitions"
- `Registers`, `leftStep`, `rightStep`, `processBlock`:
  [Appendix A](https://homes.esat.kuleuven.be/~bosselae/ripemd160/pdf/AB-9601/AB-9601.pdf#page=10), "RIPEMD-160: pseudo-code",
  the body of the loop on `i` for the block `X = X[i]`
- `compress`, `output`, `digest`:
  [Appendix A](https://homes.esat.kuleuven.be/~bosselae/ripemd160/pdf/AB-9601/AB-9601.pdf#page=10), with
  MD4's padding, which is MD5's `Spec.Md5.pad`
  ([RFC 1321 §3.1](https://www.rfc-editor.org/rfc/rfc1321#section-3.1) and
  [§3.2](https://www.rfc-editor.org/rfc/rfc1321#section-3.2)), and MD4's and MD5's byte order
  ([RFC 1321 §2](https://www.rfc-editor.org/rfc/rfc1321#section-2)), which only the test values of
  [Appendix B](https://homes.esat.kuleuven.be/~bosselae/ripemd160/pdf/AB-9601/AB-9601.pdf#page=13) fix
- `hashFunction`: the blocks of 16 words of
  [Appendix A](https://homes.esat.kuleuven.be/~bosselae/ripemd160/pdf/AB-9601/AB-9601.pdf#page=10) (64 bytes) and the 160-bit output

The paper's ⊞, ∧, ∨, ¬ and rol_s are `+`, `&&&`, `|||`, `~~~` and `ROTL^s`.
-/

namespace Spec.Ripemd

open Spec.Block (vectorChunks)
open Spec.Notation

def f (j : Fin 80) (x y z : UInt32) : UInt32 :=
  if j ≤ 15 then x ⊕ y ⊕ z
  else if j ≤ 31 then (x &&& y) ||| (~~~x &&& z)
  else if j ≤ 47 then (x ||| ~~~y) ⊕ z
  else if j ≤ 63 then (x &&& z) ||| (y &&& ~~~z)
  else x ⊕ (y ||| ~~~z)

public def K (j : Fin 80) : UInt32 :=
  if j ≤ 15 then 0x00000000
  else if j ≤ 31 then 0x5A827999
  else if j ≤ 47 then 0x6ED9EBA1
  else if j ≤ 63 then 0x8F1BBCDC
  else 0xA953FD4E

public def K' (j : Fin 80) : UInt32 :=
  if j ≤ 15 then 0x50A28BE6
  else if j ≤ 31 then 0x5C4DD124
  else if j ≤ 47 then 0x6D703EF3
  else if j ≤ 63 then 0x7A6D76E9
  else 0x00000000

public def r (j : Fin 80) : Fin 16 := #v[
   0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15,
   7,  4, 13,  1, 10,  6, 15,  3, 12,  0,  9,  5,  2, 14, 11,  8,
   3, 10, 14,  4,  9, 15,  8,  1,  2,  7,  0,  6, 13, 11,  5, 12,
   1,  9, 11, 10,  0,  8, 12,  4, 13,  3,  7, 15, 14,  5,  6,  2,
   4,  0,  5,  9,  7, 12,  2, 10, 14,  1,  3,  8, 11,  6, 15, 13][j]

public def r' (j : Fin 80) : Fin 16 := #v[
   5, 14,  7,  0,  9,  2, 11,  4, 13,  6, 15,  8,  1, 10,  3, 12,
   6, 11,  3,  7,  0, 13,  5, 10, 14, 15,  8, 12,  4,  9,  1,  2,
  15,  5,  1,  3,  7, 14,  6,  9, 11,  8, 12,  2, 10,  0,  4, 13,
   8,  6,  4,  1,  3, 11, 15,  0,  5, 12,  2, 13,  9,  7, 10, 14,
  12, 15, 10,  4,  1,  5,  8,  7,  6,  2, 13, 14,  0,  3,  9, 11][j]

public def s (j : Fin 80) : Fin 32 := #v[
  11, 14, 15, 12,  5,  8,  7,  9, 11, 13, 14, 15,  6,  7,  9,  8,
   7,  6,  8, 13, 11,  9,  7, 15,  7, 12, 15,  9, 11,  7, 13, 12,
  11, 13,  6,  7, 14,  9, 13, 15, 14,  8, 13,  6,  5, 12,  7,  5,
  11, 12, 14, 15, 14, 15,  9,  8,  9, 14,  5,  6,  8,  6,  5, 12,
   9, 15,  5, 11,  6,  8, 13, 12,  5, 12, 13, 14, 11,  8,  5,  6][j]

public def s' (j : Fin 80) : Fin 32 := #v[
   8,  9,  9, 11, 13, 15, 15,  5,  7,  7,  8, 11, 14, 14, 12,  6,
   9, 13, 15,  7, 12,  8,  9, 11,  7,  7, 12,  7,  6, 15, 13, 11,
   9,  7, 15, 11,  8,  6,  6, 14, 12, 13,  5, 14, 13, 13,  7,  5,
  15,  5,  8, 11, 14, 14,  6, 14,  6,  9, 12,  9, 12,  5, 15,  8,
   8,  5, 12,  9, 12,  5, 14,  6,  8, 13,  6,  5, 15, 13, 11, 11][j]

structure ChainingVariable where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  deriving DecidableEq, Repr

def initialValue : ChainingVariable :=
  ⟨0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0⟩

/-- The registers A, …, E of the left line, or A', …, E' of the right line. -/
structure Registers where
  A : UInt32
  B : UInt32
  C : UInt32
  D : UInt32
  E : UInt32
  deriving DecidableEq, Repr

def leftStep (X : Vector UInt32 16) (v : Registers) (j : Fin 80) : Registers :=
  let ⟨A, B, C, D, E⟩ := v
  let T := ROTL^(s j) (A + f j B C D + X[r j] + K j) + E
  { A := E, E := D, D := ROTL^10 C, C := B, B := T }

def rightStep (X : Vector UInt32 16) (v : Registers) (j : Fin 80) : Registers :=
  let ⟨A', B', C', D', E'⟩ := v
  let T := ROTL^(s' j) (A' + f (79 - j) B' C' D' + X[r' j] + K' j) + E'
  { A := E', E := D', D := ROTL^10 C', C := B', B := T }

/-- All new h0, …, h4 come from the old ones; the pseudo-code uses `T` to do this. -/
def processBlock (h : ChainingVariable) (X : Vector UInt32 16) : ChainingVariable :=
  let ⟨h0, h1, h2, h3, h4⟩ := h
  let start : Registers := ⟨h0, h1, h2, h3, h4⟩
  let lines := (List.finRange 80).foldl
    (fun lines j => (leftStep X lines.1 j, rightStep X lines.2 j)) (start, start)
  let ⟨A, B, C, D, E⟩ := lines.1
  let ⟨A', B', C', D', E'⟩ := lines.2
  ⟨h1 + C + D', h2 + D + E', h3 + E + A', h4 + A + B', h0 + B + C'⟩

/-- `processBlock` on the bytes of a block. -/
def compress (h : ChainingVariable) (block : Vector UInt8 64) : ChainingVariable :=
  processBlock h (Spec.Md5.blockWords block)

/-- h0, …, h4, each low-order byte first. -/
def output (h : ChainingVariable) : Vector UInt8 20 :=
  #v[h.h0, h.h1, h.h2, h.h3, h.h4].flatMap Spec.Endian.leWordBytes32

public def digest (msg : List UInt8) : Vector UInt8 20 :=
  output ((vectorChunks 64 (Spec.Md5.pad msg) (Spec.Md5.length_pad_mod msg)).foldl compress
    initialValue)

public abbrev hashFunction : Spec.HashFunction where
  B := 64
  L := 20
  hash := digest
  L_pos := by decide
  L_le_B := by decide

end Spec.Ripemd
