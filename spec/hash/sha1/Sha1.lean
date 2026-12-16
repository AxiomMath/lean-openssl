module

public import Sha2
import all Sha2

/-!
# SHA-1

Sources: [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf):
- `digestLen`, `hashFunction`: [§1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=8), Figure 1
- `Parity`, `f`: [§4.1.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=15)
- `K`: [§4.2.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=16)
- `sha1Iv`: [§5.3.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=19)
- `Hash5`, `messageSchedule`, `round`, `compressBlock`, `serialize`:
  [§6.1.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=23)
- `compress`: [§5.2.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=19) and
  [§6.1.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=23)
- `sha1`:
  [§6.1.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=23)–[§6.1.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=23)
-/

namespace Spec.Sha1

open Spec.Block (vectorChunks)
open Spec.Notation
open Spec.Sha2 (Ch Maj)

/-- The message digest size, in bytes. -/
public abbrev digestLen : Nat := 20

/-- A hash value H₀, …, H₄ (`H.a` is H₀), or the working variables a, …, e. -/
structure Hash5 where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32

def Parity (x y z : UInt32) : UInt32 := x ⊕ y ⊕ z

/-- `Ch` and `Maj` are SHA-256's: §4.1.2 defines the same functions. -/
def f (t : Fin 80) (x y z : UInt32) : UInt32 :=
  if t.val ≤ 19 then Ch x y z
  else if t.val ≤ 39 then Parity x y z
  else if t.val ≤ 59 then Maj x y z
  else Parity x y z

public def K (t : Fin 80) : UInt32 :=
  if t.val ≤ 19 then 0x5a827999
  else if t.val ≤ 39 then 0x6ed9eba1
  else if t.val ≤ 59 then 0x8f1bbcdc
  else 0xca62c1d6

def sha1Iv : Hash5 := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩

/-- Step 1: `messageSchedule M n` is W₀, …, W₁₅₊ₙ. -/
def messageSchedule (M : Vector UInt32 16) : (n : Nat) → Vector UInt32 (16 + n)
  | 0 => M
  | n + 1 =>
    let W := messageSchedule M n
    W.push (ROTL^1 (W[n + 13] ⊕ W[n + 8] ⊕ W[n + 2] ⊕ W[n]))

/-- Step 3, for one `t`. -/
def round (t : Fin 80) (Wt : UInt32) (v : Hash5) : Hash5 :=
  let T := ROTL^5 v.a + f t v.b v.c v.d + v.e + K t + Wt
  ⟨T, v.a, ROTL^30 v.b, v.c, v.d⟩

/-- Steps 1–4 for one block M⁽ⁱ⁾: H⁽ⁱ⁾ from H⁽ⁱ⁻¹⁾. -/
def compressBlock (H : Hash5) (M : Vector UInt32 16) : Hash5 :=
  let W := messageSchedule M 64
  let v := (List.finRange 80).foldl (fun v t => round t W[t.val] v) H
  ⟨H.a + v.a, H.b + v.b, H.c + v.c, H.d + v.d, H.e + v.e⟩

/-- `compressBlock` on the bytes of a block (§5.2.1). -/
def compress (H : Hash5) (block : Vector UInt8 64) : Hash5 :=
  compressBlock H (Spec.Sha.blockWords block)

/-- H₀ ‖ H₁ ‖ … ‖ H₄, each word big-endian. -/
def serialize (H : Hash5) : Vector UInt8 20 :=
  #v[H.a, H.b, H.c, H.d, H.e].flatMap Spec.Endian.wordBytes32

public def sha1 (M : List UInt8) : Vector UInt8 digestLen :=
  serialize ((vectorChunks 64 (M ++ Spec.Sha.padTail 64 M.length) (by
    simp only [Spec.Sha.padTail, Spec.Sha.zeroCount, Spec.Sha.lengthField, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate, Spec.Endian.length_beFixedBytes]
    omega)).foldl compress sha1Iv)

/-- SHA-1, with its block size of 64 bytes. -/
public abbrev hashFunction : Spec.HashFunction where
  B := 64
  L := digestLen
  hash := sha1
  L_pos := by decide
  L_le_B := by decide

end Spec.Sha1
