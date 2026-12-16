module

public import Endian
public import EndianTheorems
public import Notation
public import CeilDiv
public import Padding
public import Poly1305

-- The examples evaluate `String.toUTF8`, whose core definitions a module does not see otherwise.
import all Init.Data.String.Defs
import all Block
import all Endian

/-!
# ChaCha20 and AEAD_CHACHA20_POLY1305

Sources: [RFC 8439](https://www.rfc-editor.org/rfc/rfc8439)
- `quarterRound`: [§2.1](https://www.rfc-editor.org/rfc/rfc8439#section-2.1)
- `State`, `quarterRoundAt`: [§2.2](https://www.rfc-editor.org/rfc/rfc8439#section-2.2)
- `constants`, `initialState`, `serialize`: [§2.3](https://www.rfc-editor.org/rfc/rfc8439#section-2.3)
- `innerBlock`, `chacha20Block`: the pseudocode of
  [§2.3.1](https://www.rfc-editor.org/rfc/rfc8439#section-2.3.1)
- `chacha20Encrypt`: [§2.4](https://www.rfc-editor.org/rfc/rfc8439#section-2.4), the pseudocode
  of [§2.4.1](https://www.rfc-editor.org/rfc/rfc8439#section-2.4.1)
- `poly1305KeyGen`: [§2.6](https://www.rfc-editor.org/rfc/rfc8439#section-2.6), the pseudocode
  of [§2.6.1](https://www.rfc-editor.org/rfc/rfc8439#section-2.6.1)
- `macData`, `chacha20AeadEncrypt`, `chacha20AeadDecrypt`:
  [§2.8](https://www.rfc-editor.org/rfc/rfc8439#section-2.8), the pseudocode of
  [§2.8.1](https://www.rfc-editor.org/rfc/rfc8439#section-2.8.1)

§2.8's P_MAX is 2^38 - 64 bytes of plaintext. OpenSSL accepts longer inputs instead of failing as
[RFC 5116 §2.1](https://www.rfc-editor.org/rfc/rfc5116#section-2.1) requires: the block counter
carries into the nonce, so the keystream goes on with the blocks of the nonce whose first word is
one higher, starting with its Poly1305 key block. TLS cannot reach P_MAX (records are at most
2^14 + 256 bytes). Past 2^64 bytes, the lengths in `macData` wrap.
-/

namespace Spec.Chacha

open Spec.Notation
open Spec.Endian (leWords32 leFixedBytes leValue)
open Spec.Poly1305 (poly1305Mac)

/-- The RFC's `^` is `⊕` and its `<<<` is `⋘`. -/
def quarterRound (abcd : UInt32 × UInt32 × UInt32 × UInt32) :
    UInt32 × UInt32 × UInt32 × UInt32 := Id.run do
  let mut (a, b, c, d) := abcd
  a += b; d ⊕= a; d ⋘= 16
  c += d; b ⊕= c; b ⋘= 12
  a += b; d ⊕= a; d ⋘= 8
  c += d; b ⊕= c; b ⋘= 7
  return (a, b, c, d)

/-- Word `i` is in row `i / 4` and column `i % 4` of §2.2's matrix. -/
abbrev State := Vector UInt32 16

/-- `QUARTERROUND(x, y, z, w)`. -/
def quarterRoundAt (state : State) (x y z w : Fin 16) : State :=
  let (a, b, c, d) := quarterRound (state[x], state[y], state[z], state[w])
  state.set x a |>.set y b |>.set z c |>.set w d

/-- `inner_block(state)`: a column round, then a diagonal round. -/
def innerBlock (state : State) : State := Id.run do
  let mut state := state
  state := quarterRoundAt state 0 4 8 12
  state := quarterRoundAt state 1 5 9 13
  state := quarterRoundAt state 2 6 10 14
  state := quarterRoundAt state 3 7 11 15
  state := quarterRoundAt state 0 5 10 15
  state := quarterRoundAt state 1 6 11 12
  state := quarterRoundAt state 2 7 8 13
  state := quarterRoundAt state 3 4 9 14
  return state

def constants : List UInt32 := [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]

/-- `constants | key | counter | nonce`, the key and the nonce read as little-endian words. -/
def initialState (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12) : State :=
  ⟨(constants ‖ leWords32 key.toList (by simp) ‖ [counter]
      ‖ leWords32 nonce.toList (by simp)).toArray, by
    simp [constants, leWords32, Spec.Block.chunks]⟩

/-- The words one by one, each in little-endian order. -/
def serialize (state : State) : Vector UInt8 64 :=
  ⟨(state.toList.flatMap fun word => leFixedBytes 4 ⟨word.toNat, word.toNat_lt_size⟩).toArray,
    by simp [Spec.Endian.length_leFixedBytes, List.map_const']⟩

def chacha20Block (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12) :
    Vector UInt8 64 :=
  let initial := initialState key counter nonce
  let state := Nat.repeat innerBlock 10 initial
  serialize (Vector.ofFn fun i => state[i] + initial[i])

/-- The nonce with `c` added to its first word, modulo 2^32. -/
def addToFirstWord (nonce : Vector UInt8 12) (c : Nat) : Vector UInt8 12 :=
  ⟨(leFixedBytes 4 (Fin.ofNat _ (leValue (nonce.toList.take 4) + c))
      ++ nonce.toList.drop 4).toArray, by simp [Spec.Endian.length_leFixedBytes]⟩

/-- The plaintext XOR the keystream, whose block `j` is `chacha20_block(key, counter+j, nonce)`. -/
public def chacha20Encrypt (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12)
    (plaintext : List UInt8) : List UInt8 :=
  let keyStream := (List.range ⌈plaintext.length / 64⌉).flatMap fun j =>
    -- Unspecified in RFC 8439 §2.3 beyond its 32-bit counter range; OpenSSL's choice: it carries
    -- into the nonce.
    let nonce := addToFirstWord nonce ((counter.toNat + j) / 2 ^ 32)
    (chacha20Block key (counter + UInt32.ofNat j) nonce).toList
  List.zipWith (fun a b => a ⊕ b) plaintext keyStream

/-- `poly1305_key_gen(key, nonce)`: the first 32 bytes of the block for the counter 0. -/
def poly1305KeyGen (key : Vector UInt8 32) (nonce : Vector UInt8 12) : Vector UInt8 32 :=
  let block := chacha20Block key 0 nonce
  Vector.ofFn fun i : Fin 32 => block[i]

/-- `mac_data`, with `pad16` as `zeroPad 16 0`. -/
def macData (aad ciphertext : List UInt8) : List UInt8 :=
  aad ‖ Spec.zeroPad 16 0 aad ‖ ciphertext ‖ Spec.zeroPad 16 0 ciphertext ‖
    leFixedBytes 8 (Fin.ofNat (UInt8.size ^ 8) aad.length) ‖
    leFixedBytes 8 (Fin.ofNat (UInt8.size ^ 8) ciphertext.length)

/-- `chacha20_aead_encrypt(aad, key, iv, constant, plaintext)`, with the nonce
`constant | iv` as one argument. -/
public def chacha20AeadEncrypt (key : Vector UInt8 32) (nonce : Vector UInt8 12)
    (aad plaintext : List UInt8) : List UInt8 × Vector UInt8 16 :=
  -- OpenSSL deviates from RFC 5116 §2.1 and RFC 8439 §2.8: it encrypts a plaintext longer than
  -- P_MAX instead of failing (see the module doc).
  let otk := poly1305KeyGen key nonce
  let ciphertext := chacha20Encrypt key 1 nonce plaintext
  let tag := poly1305Mac otk (macData aad ciphertext)
  (ciphertext, tag)

/-- `none` if the tags do not match. -/
public def chacha20AeadDecrypt (key : Vector UInt8 32) (nonce : Vector UInt8 12)
    (aad ciphertext tag : List UInt8) : Option (List UInt8) :=
  let otk := poly1305KeyGen key nonce
  -- OpenSSL deviates from RFC 5116 §2.1 and RFC 8439 §2.8: it decrypts a ciphertext longer than
  -- C_MAX instead of failing.
  -- OpenSSL deviates from RFC 8439 §2.8 and §4: decryption accepts a 1–16 byte prefix.
  -- The RFC requires comparison of the complete 16-byte tag.
  if 1 ≤ tag.length ∧ tag.length ≤ 16
      ∧ (poly1305Mac otk (macData aad ciphertext)).toList.take tag.length = tag then
    some (chacha20Encrypt key 1 nonce ciphertext)
  else
    none

end Spec.Chacha
