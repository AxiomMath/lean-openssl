module

public import Endian
public import EndianTheorems
public import Block
public import Notation
public import CeilDivTheorems
public import PaddingTheorems
public import Aes
import all Aes
import all CeilDiv
import all Endian
import all Padding

/-!
# Deterministic random bit generators: CTR_DRBG

Sources: [NIST SP 800-90A Rev. 1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf):
- `leftmost`, `rightmost`, `select`: [§5](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=18)
- `reseedInterval`, `maxBytesPerRequest`, `maxInputBytes`:
  [§10.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=46), Table 2, and
  [§10.2.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=57), Table 3 (AES)
- `defaultPersonalizationString`: [§8.7.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=30)
- `Mechanism`: the instantiate, reseed and generate algorithms of
  [§10](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=46), with their limits from
  Table 2 or Table 3
- `Drbg`: [§8.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=22), the internal state (the working
  state and the reseed counter)
- `Drbg.instantiate`: [§9.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=35), steps 3, 6, 9 and 11
- `Drbg.reseed`: [§9.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=38), steps 3, 4, 6 and 7
- `Drbg.generate`: [§9.3.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=41), for an instantiation
  without prediction resistance that does not reseed in the generate function (the implementation
  notes after the generate process)
- `blocklen`, `CtrAlg`, `CtrAlg.seedlen`, `CtrAlg.maxRequest`:
  [§10.2.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=57), Table 3, the AES columns
- `blockEncrypt`: [§10.3.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=69), with the cipher of
  [FIPS 197](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=19)
- `BCC`: [§10.3.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=69)
- `blockCipherDf`: [§10.3.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=68)
- `CtrDrbg.State`: [§10.2.1.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=59), items 1a and 1b
- `CtrDrbg.inc`: [§10.2.1.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=60), step 2.1
- `CtrDrbg.update`: [§10.2.1.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=60)
- `CtrDrbg.padToSeedlen`: [§10.2.1.3.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=61), steps 1 and 2,
  the same as in [§10.2.1.4.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=63) and
  [§10.2.1.5.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=64)
- `CtrDrbg.instantiate`, `CtrDrbg.reseed`: [§10.2.1.3.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=61)
  and [§10.2.1.4.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=63), and
  [§10.2.1.3.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=62) and
  [§10.2.1.4.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=63) with the derivation function
- `CtrDrbg.generate`: [§10.2.1.5.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=64), and
  [§10.2.1.5.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=66) with the derivation function,
  steps 2 to 6 and 8
- `ctrDrbg`: [§10.2.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=57) and Table 3

All lengths are in bytes, so a CTR_DRBG counter field that is not a whole number of bytes is not
modelled. The caller supplies the entropy input and the nonce.
-/

namespace Spec.Drbg

open Spec.Notation
open Spec.Endian (beFixedBytes beValue length_beFixedBytes)

def leftmost (V : Vector α n) (a : Nat) (h : a ≤ n) : Vector α a :=
  (V.take a).cast (Nat.min_eq_left h)

def rightmost (V : Vector α n) (a : Nat) (h : a ≤ n) : Vector α a :=
  (V.drop (n - a)).cast (by omega)

/-- The bytes `a` to `b` of `V`, counted from 1. -/
def select (V : Vector α n) (a b : Nat) (ha : 1 ≤ a) (h : b ≤ n) : Vector α (b + 1 - a) :=
  ((V.drop (a - 1)).take (b + 1 - a)).cast (by omega)

/-- Table 2 and Table 3: `reseed_interval` is at most 2^48 requests. -/
public def reseedInterval : Nat := 2 ^ 48

/-- Table 2 and Table 3: `max_number_of_bits_per_request` is at most 2^19 bits. -/
def maxBytesPerRequest : Nat := 2 ^ 19 / 8

/-- Table 2, and Table 3 with the derivation function: the maximum length of the entropy input,
the personalization string and the additional input. -/
def maxInputBytes : Nat :=
  -- Unspecified in NIST SP 800-90A §9.1 (the maximum is implementation dependent, at most that of
  -- §10.1 and §10.2.1); OpenSSL's choice: 2^31 − 1 bytes.
  2 ^ 31 - 1

def defaultPersonalizationString : List UInt8 := "OpenSSL NIST SP 800-90A DRBG".toUTF8.toList ++ [0]

/-- A DRBG mechanism of §10, whose algorithms return `none` for inputs that they are not defined
on. -/
public structure Mechanism (σ : Type) where
  /-- `(entropy_input, nonce, personalization_string) ↦ initial working state`. -/
  instantiate : List UInt8 → List UInt8 → List UInt8 → Option σ
  /-- `(working state, entropy_input, additional_input) ↦ new working state`. -/
  reseed : σ → List UInt8 → List UInt8 → Option σ
  /-- `(working state, reseed_counter, requested number of bytes, additional_input) ↦
  (returned bits, new working state)`. -/
  generate : σ → Nat → Nat → List UInt8 → Option (List UInt8 × σ)
  /-- `min_length` of the entropy input. -/
  minEntropyInputLength : Nat
  /-- `max_length` of the entropy input. -/
  maxEntropyInputLength : Nat
  maxPersonalizationStringLength : Nat
  maxAdditionalInputLength : Nat
  /-- `max_number_of_bits_per_request`, in bytes. -/
  maxRequest : Nat
  reseedInterval : Nat

/-- The internal state, which `generate` tests against `reseed_interval` (step 1 of §10's generate
algorithms). -/
public structure Drbg (σ : Type) where
  state : σ
  reseedCounter : Nat
  deriving @[expose] DecidableEq, Inhabited

section
variable {σ : Type}

/-- `personalization_string` is `none` if the caller gives no personalization string. -/
public def instantiate (m : Mechanism σ) (entropy_input nonce : List UInt8)
    (personalization_string : Option (List UInt8)) : Option (Drbg σ) :=
  -- Unspecified in NIST SP 800-90A §8.7.1; OpenSSL's choice.
  let personalization_string := personalization_string.getD defaultPersonalizationString
  if m.maxPersonalizationStringLength < personalization_string.length then none
  else if entropy_input.length < m.minEntropyInputLength
      ∨ m.maxEntropyInputLength < entropy_input.length then none
  -- The instantiate algorithms set `reseed_counter = 1`.
  else (m.instantiate entropy_input nonce personalization_string).map fun s => ⟨s, 1⟩

public def reseed (m : Mechanism σ) (d : Drbg σ) (entropy_input additional_input : List UInt8) :
    Option (Drbg σ) :=
  if m.maxAdditionalInputLength < additional_input.length then none
  else if entropy_input.length < m.minEntropyInputLength
      ∨ m.maxEntropyInputLength < entropy_input.length then none
  -- The reseed algorithms set `reseed_counter = 1`.
  else (m.reseed d.state entropy_input additional_input).map fun s => ⟨s, 1⟩

/-- The default `additional_input` is the Null string. -/
public def generate (m : Mechanism σ) (d : Drbg σ) (requested_number_of_bytes : Nat)
    (additional_input : List UInt8 := []) : Option (List UInt8 × Drbg σ) :=
  if m.maxRequest < requested_number_of_bytes then none
  else if m.maxAdditionalInputLength < additional_input.length then none
  -- A reseed is required: the instantiation can no longer be used.
  else if m.reseedInterval < d.reseedCounter then none
  -- The generate algorithms add 1 to `reseed_counter`.
  else (m.generate d.state d.reseedCounter requested_number_of_bytes additional_input).map
    fun (returned_bits, s) => (returned_bits, ⟨s, d.reseedCounter + 1⟩)

end

/-! ## CTR_DRBG -/

/-- `blocklen`, in bytes. -/
public def blocklen : Nat := 128 / 8

/-- An AES column of Table 3, whether the derivation function is used, and `ctr_len`. -/
public structure CtrAlg where
  /-- `Nk` of FIPS 197. -/
  nk : Nat
  nk_ok : Spec.Aes.ValidNk nk
  useDf : Bool
  /-- `ctr_len`, in bytes. -/
  ctr_len : Nat
  ctr_len_ok : 1 ≤ ctr_len ∧ ctr_len ≤ blocklen

/-- `keylen`, in bytes. -/
public def CtrAlg.keylen (a : CtrAlg) : Nat := 4 * a.nk

/-- `seedlen`, in bytes. -/
public def CtrAlg.seedlen (a : CtrAlg) : Nat := blocklen + a.keylen

/-- `Block_Cipher_df` can return `seedlen` bytes. -/
theorem CtrAlg.seedlen_le (a : CtrAlg) : a.seedlen ≤ 512 / 8 := by
  have := a.nk_ok
  simp only [CtrAlg.seedlen, CtrAlg.keylen, blocklen]
  omega

/-- `max_number_of_bits_per_request`, in bytes. -/
def CtrAlg.maxRequest (a : CtrAlg) : Nat :=
  min ((2 ^ (8 * a.ctr_len) - 4) * blocklen) maxBytesPerRequest

def blockEncrypt (a : CtrAlg) (Key : Vector UInt8 a.keylen)
    (input_block : Vector UInt8 blocklen) : Vector UInt8 blocklen :=
  Spec.Aes.aes a.nk Key input_block a.nk_ok

def BCC (a : CtrAlg) (Key : Vector UInt8 a.keylen) (data : List UInt8)
    (hdata : data.length % blocklen = 0) : Vector UInt8 blocklen :=
  let chaining_value := Vector.replicate blocklen 0
  (Spec.Block.vectorChunks blocklen data hdata).foldl
    (fun chaining_value block => blockEncrypt a Key (chaining_value ⊕ block)) chaining_value

/-- `Block_Cipher_df`, where round `i` of step 13, counting from 1, has applied
`Block_Encrypt (K, ·)` `i` times to the `X` of step 11. -/
def blockCipherDf (a : CtrAlg) (input_string : List UInt8) (no_of_bytes_to_return : Nat)
    (_hmax : no_of_bytes_to_return ≤ 512 / 8) : Vector UInt8 no_of_bytes_to_return :=
  let L := beFixedBytes 4 (Fin.ofNat _ input_string.length)
  let N := beFixedBytes 4 (Fin.ofNat _ no_of_bytes_to_return)
  let S := L ‖ N ‖ input_string ‖ [0x80]
  let S := S ‖ Spec.zeroPad blocklen 0 S
  have hS : S.length % blocklen = 0 := Spec.length_append_zeroPad_mod (by decide) 0 _
  let K := leftmost (Vector.ofFn fun j : Fin 0x20 => UInt8.ofNat j) a.keylen
    (by have := a.nk_ok; simp only [CtrAlg.keylen]; omega)
  let temp := Vector.ofFn fun i : Fin ⌈(a.keylen + blocklen) / blocklen⌉ =>
    let IV := beFixedBytes 4 (Fin.ofNat _ i) ‖ List.replicate (blocklen - 4) 0
    BCC a K (IV ‖ S) (by simp [IV, length_beFixedBytes, blocklen] at hS ⊢; omega)
  have htemp : a.keylen + blocklen ≤ ⌈(a.keylen + blocklen) / blocklen⌉ * blocklen :=
    Spec.le_ceilDiv_mul _ _ (by decide)
  let K := leftmost temp.flatten a.keylen (by omega)
  let X : Vector UInt8 blocklen :=
    (select temp.flatten (a.keylen + 1) (a.keylen + blocklen) (by omega) htemp).cast (by omega)
  let temp := Vector.ofFn fun i : Fin ⌈no_of_bytes_to_return / blocklen⌉ =>
    Nat.repeat (blockEncrypt a K) (i + 1) X
  leftmost temp.flatten no_of_bytes_to_return (Spec.le_ceilDiv_mul _ _ (by decide))

/-- The working state, without the reseed counter (`Drbg.reseedCounter`). -/
public structure CtrDrbg.State (a : CtrAlg) where
  V : Vector UInt8 blocklen
  Key : Vector UInt8 a.keylen
  deriving @[expose] DecidableEq, Inhabited

namespace CtrDrbg

/-- Step 2.1 of `CTR_DRBG_Update`, also step 4.1 of the generate algorithms. -/
def inc (a : CtrAlg) (V : Vector UInt8 blocklen) : Vector UInt8 blocklen :=
  if a.ctr_len < blocklen then
    let inc := beFixedBytes a.ctr_len
      (Fin.ofNat _ (beValue (rightmost V a.ctr_len a.ctr_len_ok.2).toList + 1))
    ⟨((leftmost V (blocklen - a.ctr_len) (by omega)).toList ‖ inc).toArray,
      by have := a.ctr_len_ok; simp [inc, length_beFixedBytes]; omega⟩
  else ⟨(beFixedBytes blocklen (Fin.ofNat _ (beValue V.toList + 1))).toArray,
    by simp [length_beFixedBytes]⟩

/-- `CTR_DRBG_Update`, where round `j` of step 2, counting from 1, has incremented `V` `j` times. -/
def update (a : CtrAlg) (provided_data : Vector UInt8 a.seedlen) (Key : Vector UInt8 a.keylen)
    (V : Vector UInt8 blocklen) : State a :=
  let temp := Vector.ofFn fun j : Fin ⌈a.seedlen / blocklen⌉ =>
    blockEncrypt a Key (Nat.repeat (inc a) (j + 1) V)
  let temp := leftmost temp.flatten a.seedlen (Spec.le_ceilDiv_mul _ _ (by decide))
  let temp := temp ⊕ provided_data
  let Key := leftmost temp a.keylen (by simp only [CtrAlg.seedlen]; omega)
  let V := rightmost temp blocklen (by simp only [CtrAlg.seedlen]; omega)
  { V, Key }

def padToSeedlen (a : CtrAlg) (x : List UInt8) (hx : x.length ≤ a.seedlen) :
    Vector UInt8 a.seedlen :=
  ⟨(x ‖ List.replicate (a.seedlen - x.length) 0).toArray, by simp; omega⟩

/-- Without the derivation function, the nonce is not used. -/
public def instantiate (a : CtrAlg) (entropy_input nonce personalization_string : List UInt8) :
    Option (State a) :=
  if a.useDf then
    let seed_material := entropy_input ‖ nonce ‖ personalization_string
    let seed_material := blockCipherDf a seed_material a.seedlen a.seedlen_le
    some (update a seed_material (Vector.replicate a.keylen 0) (Vector.replicate blocklen 0))
  else if h : entropy_input.length = a.seedlen ∧ personalization_string.length ≤ a.seedlen then
    let personalization_string := padToSeedlen a personalization_string h.2
    let entropy_input : Vector UInt8 a.seedlen := ⟨entropy_input.toArray, by simp [h.1]⟩
    let seed_material := entropy_input ⊕ personalization_string
    some (update a seed_material (Vector.replicate a.keylen 0) (Vector.replicate blocklen 0))
  else none

def reseed (a : CtrAlg) (s : State a) (entropy_input additional_input : List UInt8) :
    Option (State a) :=
  if a.useDf then
    let seed_material := entropy_input ‖ additional_input
    let seed_material := blockCipherDf a seed_material a.seedlen a.seedlen_le
    some (update a seed_material s.Key s.V)
  else if h : entropy_input.length = a.seedlen ∧ additional_input.length ≤ a.seedlen then
    let additional_input := padToSeedlen a additional_input h.2
    let entropy_input : Vector UInt8 a.seedlen := ⟨entropy_input.toArray, by simp [h.1]⟩
    let seed_material := entropy_input ⊕ additional_input
    some (update a seed_material s.Key s.V)
  else none

/-- In round `j` of step 4, counting from 1, step 4.1 has incremented `V` `j` times. -/
def generate (a : CtrAlg) (s : State a) (requested_number_of_bytes : Nat)
    (additional_input : List UInt8) : Option (Vector UInt8 requested_number_of_bytes × State a) :=
  let step2 : Option (Vector UInt8 a.seedlen × State a) :=
    if additional_input ≠ [] then
      if a.useDf then
        let additional_input := blockCipherDf a additional_input a.seedlen a.seedlen_le
        some (additional_input, update a additional_input s.Key s.V)
      else if h : additional_input.length ≤ a.seedlen then
        let additional_input := padToSeedlen a additional_input h
        some (additional_input, update a additional_input s.Key s.V)
      else none
    else some (Vector.replicate a.seedlen 0, s)
  step2.map fun (additional_input, s) =>
    let rounds := ⌈requested_number_of_bytes / blocklen⌉
    let temp := Vector.ofFn fun j : Fin rounds =>
      blockEncrypt a s.Key (Nat.repeat (inc a) (j + 1) s.V)
    let V := Nat.repeat (inc a) rounds s.V
    let returned_bits := leftmost temp.flatten requested_number_of_bytes
      (Spec.le_ceilDiv_mul _ _ (by decide))
    (returned_bits, update a additional_input s.Key V)

end CtrDrbg

/-- CTR_DRBG with `a`, at the highest security strength of its AES column in Table 3: `keylen`. -/
public def ctrDrbg (a : CtrAlg) : Mechanism (CtrDrbg.State a) where
  instantiate := CtrDrbg.instantiate a
  reseed := CtrDrbg.reseed a
  generate s _reseed_counter requested_number_of_bytes additional_input :=
    (CtrDrbg.generate a s requested_number_of_bytes additional_input).map
      (Prod.map Vector.toList id)
  minEntropyInputLength := if a.useDf then a.keylen else a.seedlen
  maxEntropyInputLength := if a.useDf then maxInputBytes else a.seedlen
  maxPersonalizationStringLength := if a.useDf then maxInputBytes else a.seedlen
  maxAdditionalInputLength := if a.useDf then maxInputBytes else a.seedlen
  maxRequest := a.maxRequest
  reseedInterval := reseedInterval

end Spec.Drbg
