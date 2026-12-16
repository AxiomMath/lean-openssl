module

public import Block
public import Endian
public import EndianTheorems
public import Notation
public import HashFunction
import all Block
import all Endian

/-!
# SHA-2

Sources: [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf):
- `oneBitByte`, `zeroCount`, `lengthField`, `padTail`:
  [§5.1.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=18) (`b = 64`) and
  [§5.1.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=18) (`b = 128`), on byte strings
- `Sha.blockWords`: [§5.2.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=19)
- `Sha512.blockWords`: [§5.2.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=19)
- `Ch`, `Maj`, `Sha256.bigSigma0` … `Sha256.smallSigma1`, `Sha512.bigSigma0` … `Sha512.smallSigma1`:
  [§4.1.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=15) and
  [§4.1.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=16)
- `Sha256.K`: [§4.2.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=16)
- `Sha512.K`: [§4.2.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=17)
- `Hash32`, `messageSchedule`, `round`, `compressBlock`, `serialize32`:
  [§6.2.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=27)
- `Sha256.finalHashValue`:
  [§6.2.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=27)–[§6.2.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=27)
- `Hash64`, `serialize64`: with the same three steps,
  [§6.4.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=29)
- `Sha512.finalHashValue`:
  [§6.4.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=29)–[§6.4.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=29)
- `sha224Iv`, `sha256Iv`, `sha384Iv`, `sha512Iv`:
  [§5.3.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=19)–[§5.3.5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=20)
- `sha512_224Iv`, `sha512_256Iv`:
  [§5.3.6.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=22),
  [§5.3.6.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=22)
- `sha256`: [§6.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=26)
- `sha224`: [§6.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=28)
- `sha512`: [§6.4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=29)
- `sha384`: [§6.5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=31)
- `sha512_224`: [§6.6](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=31)
- `sha512_256`: [§6.7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=31)
- `Variant`, `blockLen`, `digestLen`, `hashFunction`:
  [§1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=8), Figure 1
- `hash`:
  [§6.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=26)–[§6.7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=31)

FIPS 180-4's `∧` and `¬` on words are `&&&` and `~~~`.
-/

open Spec.Block (chunks vectorChunks)
open Spec.Notation

/-! ## Padding and parsing -/

namespace Spec.Sha

/-- The bit "1", followed by seven of the "0" bits. -/
public def oneBitByte : UInt8 := 0x80

/-- The other "0" bits, as bytes: the fewest that leave room for the length field at the end
of a `b`-byte block. -/
public def zeroCount (b len : Nat) : Nat := (b - (len + 1 + b / 8) % b) % b

/-- The message length in bits modulo `2 ^ b`, as a `b / 8`-byte big-endian integer. -/
public def lengthField (b len : Nat) : List UInt8 :=
  -- Unspecified in FIPS 180-4 §§5.1.1–5.1.2, which restrict the input to a length that fits this
  -- field; OpenSSL's choice for longer messages: it retains the low bits.
  Spec.Endian.beFixedBytes (b / 8) (Fin.ofNat (UInt8.size ^ (b / 8)) (8 * len))

/-- The bytes that padding appends to a message of `len` bytes, for `b`-byte blocks. -/
public def padTail (b len : Nat) : List UInt8 :=
  [oneBitByte] ‖ List.replicate (zeroCount b len) 0 ‖ lengthField b len

/-- The words M₀, …, M₁₅ of a 64-byte block. -/
public def blockWords (block : Vector UInt8 64) : Vector UInt32 16 :=
  ⟨(Spec.Endian.beWords32 block.toList (by simp)).toArray, by
    simp [Spec.Endian.beWords32, Spec.Block.chunks]⟩

end Spec.Sha

namespace Spec.Sha2

/-! ## Hash computation (FIPS 180-4 §§6.2.2 and 6.4.2) -/

/-- The eight hash words H₀, …, H₇, also used for the working variables a, …, h. -/
public structure WorkingState (Word : Type) where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  f : Word
  g : Word
  h : Word

public abbrev Hash32 := WorkingState UInt32
public abbrev Hash64 := WorkingState UInt64

public def Ch {Word : Type} [AndOp Word] [XorOp Word] [Complement Word] (x y z : Word) : Word :=
  (x &&& y) ⊕ (~~~x &&& z)

public def Maj {Word : Type} [AndOp Word] [XorOp Word] (x y z : Word) : Word :=
  (x &&& y) ⊕ (x &&& z) ⊕ (y &&& z)

structure Sigmas (Word : Type) where
  bigSigma0 : Word → Word
  bigSigma1 : Word → Word
  smallSigma0 : Word → Word
  smallSigma1 : Word → Word

section
variable {Word : Type} [Add Word] (s : Sigmas Word)

/-- Step 1 extends the sixteen block words to the full message schedule. -/
def messageSchedule (M : Vector Word 16) : (n : Nat) → Vector Word (16 + n)
  | 0 => M
  | n + 1 =>
    let W := messageSchedule M n
    W.push (s.smallSigma1 W[n + 14] + W[n + 9] + s.smallSigma0 W[n + 1] + W[n])

variable [AndOp Word] [XorOp Word] [Complement Word]

/-- Step 3 updates the working variables for one round. -/
def round (Kt Wt : Word) (v : WorkingState Word) : WorkingState Word :=
  let T₁ := v.h + s.bigSigma1 v.e + Ch v.e v.f v.g + Kt + Wt
  let T₂ := s.bigSigma0 v.a + Maj v.a v.b v.c
  ⟨T₁ + T₂, v.a, v.b, v.c, v.d + T₁, v.e, v.f, v.g⟩

/-- Steps 1–4 for one block, using one round per constant. -/
def compressBlock {rounds : Nat} (K : Vector Word rounds) (H : WorkingState Word)
    (M : Vector Word 16) (enough : 16 ≤ rounds := by decide) : WorkingState Word :=
  let W := (messageSchedule s M (rounds - 16)).cast (by omega : 16 + (rounds - 16) = rounds)
  let v := (List.finRange rounds).foldl (fun v t => round s K[t] W[t] v) H
  ⟨H.a + v.a, H.b + v.b, H.c + v.c, H.d + v.d, H.e + v.e, H.f + v.f, H.g + v.g, H.h + v.h⟩

end

/-! ## SHA-224 and SHA-256 -/

namespace Sha256

public def bigSigma0 (x : UInt32) : UInt32 := ROTR^2 x ⊕ ROTR^13 x ⊕ ROTR^22 x

public def bigSigma1 (x : UInt32) : UInt32 := ROTR^6 x ⊕ ROTR^11 x ⊕ ROTR^25 x

public def smallSigma0 (x : UInt32) : UInt32 := ROTR^7 x ⊕ ROTR^18 x ⊕ SHR^3 x

public def smallSigma1 (x : UInt32) : UInt32 := ROTR^17 x ⊕ ROTR^19 x ⊕ SHR^10 x

def sigmas : Sigmas UInt32 := ⟨bigSigma0, bigSigma1, smallSigma0, smallSigma1⟩

public def K : Vector UInt32 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- `compressBlock` on the bytes of a block. -/
def compress (H : Hash32) (block : Vector UInt8 64) : Hash32 :=
  compressBlock sigmas K H (Spec.Sha.blockWords block)

/-- H⁽ᴺ⁾ from H⁽⁰⁾ = `H0`. -/
def finalHashValue (H0 : Hash32) (M : List UInt8) : Hash32 :=
  (vectorChunks 64 (M ++ Spec.Sha.padTail 64 M.length) (by
    simp only [Spec.Sha.padTail, Spec.Sha.zeroCount, Spec.Sha.lengthField, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate, Spec.Endian.length_beFixedBytes]
    omega)).foldl compress H0

end Sha256

/-- H₀ ‖ H₁ ‖ … ‖ H₇, each word big-endian. -/
def serialize32 (H : Hash32) : Vector UInt8 32 :=
  #v[H.a, H.b, H.c, H.d, H.e, H.f, H.g, H.h].flatMap Spec.Endian.wordBytes32

public def sha224Iv : Hash32 :=
  ⟨0xc1059ed8, 0x367cd507, 0x3070dd17, 0xf70e5939,
   0xffc00b31, 0x68581511, 0x64f98fa7, 0xbefa4fa4⟩

public def sha256Iv : Hash32 :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

public def sha256 (M : List UInt8) : Vector UInt8 32 := serialize32 (Sha256.finalHashValue sha256Iv M)

/-- The left-most 224 bits of H⁽ᴺ⁾. -/
public def sha224 (M : List UInt8) : Vector UInt8 28 :=
  (serialize32 (Sha256.finalHashValue sha224Iv M)).take 28

/-! ## SHA-384, SHA-512, SHA-512/224 and SHA-512/256 -/

namespace Sha512

public def bigSigma0 (x : UInt64) : UInt64 := ROTR^28 x ⊕ ROTR^34 x ⊕ ROTR^39 x

public def bigSigma1 (x : UInt64) : UInt64 := ROTR^14 x ⊕ ROTR^18 x ⊕ ROTR^41 x

public def smallSigma0 (x : UInt64) : UInt64 := ROTR^1 x ⊕ ROTR^8 x ⊕ SHR^7 x

public def smallSigma1 (x : UInt64) : UInt64 := ROTR^19 x ⊕ ROTR^61 x ⊕ SHR^6 x

def sigmas : Sigmas UInt64 := ⟨bigSigma0, bigSigma1, smallSigma0, smallSigma1⟩

public def K : Vector UInt64 80 := #v[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- The words M₀, …, M₁₅ of a 128-byte block. -/
def blockWords (block : Vector UInt8 128) : Vector UInt64 16 :=
  ⟨(Spec.Endian.beWords64 block.toList (by simp)).toArray, by
    simp [Spec.Endian.beWords64, Spec.Block.chunks]⟩

/-- `compressBlock` on the bytes of a block. -/
def compress (H : Hash64) (block : Vector UInt8 128) : Hash64 :=
  compressBlock sigmas K H (blockWords block)

/-- H⁽ᴺ⁾ from H⁽⁰⁾ = `H0`. -/
def finalHashValue (H0 : Hash64) (M : List UInt8) : Hash64 :=
  (vectorChunks 128 (M ++ Spec.Sha.padTail 128 M.length) (by
    simp only [Spec.Sha.padTail, Spec.Sha.zeroCount, Spec.Sha.lengthField, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate, Spec.Endian.length_beFixedBytes]
    omega)).foldl compress H0

end Sha512

/-- H₀ ‖ H₁ ‖ … ‖ H₇, each word big-endian. -/
public def serialize64 (H : Hash64) : Vector UInt8 64 :=
  #v[H.a, H.b, H.c, H.d, H.e, H.f, H.g, H.h].flatMap Spec.Endian.wordBytes64

public def sha384Iv : Hash64 :=
  ⟨0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17,
   0x152fecd8f70e5939, 0x67332667ffc00b31, 0x8eb44a8768581511,
   0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4⟩

public def sha512Iv : Hash64 :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b,
   0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
   0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

public def sha512_224Iv : Hash64 :=
  ⟨0x8c3d37c819544da2, 0x73e1996689dcd4d6, 0x1dfab7ae32ff9c82,
   0x679dd514582f9fcf, 0x0f6d2b697bd44da8, 0x77e36f7304c48942,
   0x3f9d85a86a1d36c8, 0x1112e6ad91d692a1⟩

public def sha512_256Iv : Hash64 :=
  ⟨0x22312194fc2bf72c, 0x9f555fa3c84c64c2, 0x2393b86b6f53b151,
   0x963877195940eabd, 0x96283ee2a88effe3, 0xbe5e1e2553863992,
   0x2b0199fc2c85b8aa, 0x0eb72ddc81c52ca2⟩

public def sha512 (M : List UInt8) : Vector UInt8 64 := serialize64 (Sha512.finalHashValue sha512Iv M)

/-- The left-most 384 bits of H⁽ᴺ⁾. -/
public def sha384 (M : List UInt8) : Vector UInt8 48 :=
  (serialize64 (Sha512.finalHashValue sha384Iv M)).take 48

/-- The left-most 224 bits of H⁽ᴺ⁾. -/
public def sha512_224 (M : List UInt8) : Vector UInt8 28 :=
  (serialize64 (Sha512.finalHashValue sha512_224Iv M)).take 28

/-- The left-most 256 bits of H⁽ᴺ⁾. -/
public def sha512_256 (M : List UInt8) : Vector UInt8 32 :=
  (serialize64 (Sha512.finalHashValue sha512_256Iv M)).take 32

/-! ## The six hash functions -/

public inductive Variant where
  | sha224 | sha256 | sha384 | sha512 | sha512_224 | sha512_256
  deriving BEq, Repr

/-- The block size, in bytes. -/
public def blockLen : Variant → Nat
  | .sha224 | .sha256 => 64
  | _ => 128

/-- The message digest size, in bytes. -/
public abbrev digestLen : Variant → Nat
  | .sha224 => 28 | .sha256 => 32 | .sha384 => 48
  | .sha512 => 64 | .sha512_224 => 28 | .sha512_256 => 32

public def hash : (v : Variant) → List UInt8 → Vector UInt8 (digestLen v)
  | .sha224 => sha224
  | .sha256 => sha256
  | .sha384 => sha384
  | .sha512 => sha512
  | .sha512_224 => sha512_224
  | .sha512_256 => sha512_256

public abbrev hashFunction (v : Variant) : Spec.HashFunction where
  B := blockLen v
  L := digestLen v
  hash := Sha2.hash v
  L_pos := by cases v <;> decide
  L_le_B := by cases v <;> decide

end Spec.Sha2
