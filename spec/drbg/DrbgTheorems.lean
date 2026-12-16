module

public import Drbg
-- An example unfolds `String.toUTF8`, which core does not expose to a module.
import all Init.Data.String.Defs
import all Aes
import all Block
import all CeilDiv
import all Drbg
import all Endian
import all Notation
import all Padding

/-!
# Deterministic random bit generators: theorems and examples for `Drbg.lean`

Sources:
- Examples: NIST's example values for CTR_DRBG
  [without](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/CTR_DRBG_noDF.pdf)
  and
  [with](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/CTR_DRBG_withDF.pdf)
  the derivation function, the first AES-128 case
-/

namespace Spec.Drbg

/-! ## Examples -/

open Spec.Notation
open Spec.Endian (beFixedBytes beValue length_beFixedBytes)

/-- AES-128 without and with the derivation function, the AES column of NIST's examples. -/
public def aes128NoDf : CtrAlg := ⟨4, by decide, false, blocklen, by decide⟩
public def aes128Df : CtrAlg := ⟨4, by decide, true, blocklen, by decide⟩

-- NIST's first AES-128 case without the derivation function: an empty personalization string
-- and a request of 256 bits without additional input.
example :
    let V : Vector UInt8 16 :=
      #v[0x13, 0x99, 0xc8, 0xdd, 0x74, 0xa3, 0xb5, 0x85, 0xeb, 0x31, 0xd8, 0xa2, 0x6d, 0xaf, 0xe0,
       0x67]
    let Key : Vector UInt8 16 :=
      #v[0x58, 0xe3, 0xfe, 0xcd, 0xfe, 0x7b, 0x36, 0x66, 0x3e, 0x76, 0x17, 0x5c, 0xa8, 0xea, 0x4b,
       0x55]
    instantiate (ctrDrbg aes128NoDf) ((List.range 0x20).map UInt8.ofNat) [] (some [])
        = some ⟨⟨V, Key⟩, 1⟩
    ∧ (generate (ctrDrbg aes128NoDf) ⟨⟨V, Key⟩, 1⟩ 32).map Prod.fst = some
      [0x16, 0x86, 0xff, 0xcf, 0x9f, 0x35, 0x8b, 0xe7, 0x44, 0x52, 0xe6, 0x47, 0xba, 0x15, 0x6a,
       0xab, 0x05, 0x13, 0x57, 0x97, 0x11, 0x7f, 0xd1, 0xab, 0x31, 0x7d, 0x31, 0x8c, 0x66, 0x0e,
       0x3d, 0x18] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

-- NIST's first AES-128 case with the derivation function: the same, with a nonce.
example :
    let V : Vector UInt8 16 :=
      #v[0x55, 0x86, 0x04, 0xdc, 0xb8, 0x85, 0xf8, 0xf6, 0x06, 0x4c, 0xbd, 0x19, 0xd7, 0xf6, 0xe8,
       0x53]
    let Key : Vector UInt8 16 :=
      #v[0xe0, 0x60, 0xc7, 0x0a, 0x09, 0xd1, 0x8b, 0x0a, 0x96, 0x48, 0x21, 0x3e, 0x18, 0xae, 0xa7,
       0xac]
    instantiate (ctrDrbg aes128Df) ((List.range 0x20).map UInt8.ofNat)
        [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27] (some []) = some ⟨⟨V, Key⟩, 1⟩
    ∧ (generate (ctrDrbg aes128Df) ⟨⟨V, Key⟩, 1⟩ 32).map Prod.fst = some
      [0x8c, 0xf5, 0x9c, 0x8c, 0xf6, 0x88, 0x8b, 0x96, 0xeb, 0x1c, 0x1e, 0x3e, 0x79, 0xd8, 0x23,
       0x87, 0xaf, 0x08, 0xa9, 0xe5, 0xff, 0x75, 0xe2, 0x3f, 0x1f, 0xbc, 0xd4, 0x55, 0x9b, 0x6b,
       0x99, 0x7e] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

example : leftmost #v[1, 2, 3, 4, 5] 2 (by decide) = #v[1, 2]
    ∧ rightmost #v[1, 2, 3, 4, 5] 2 (by decide) = #v[4, 5]
    ∧ select #v[1, 2, 3, 4, 5] 2 4 (by decide) (by decide) = #v[2, 3, 4] := by decide

-- The personalization string when the caller gives none: 28 ASCII characters and a zero byte.
example : defaultPersonalizationString.length = 29 := by decide +kernel

example : aes128Df.maxRequest = maxBytesPerRequest
    ∧ ({ aes128Df with ctr_len := 1, ctr_len_ok := by decide } : CtrAlg).maxRequest
      = (2 ^ 8 - 4) * blocklen := by decide

-- A counter field of 4 bytes wraps without a carry into the rest of `V`; a counter field of a
-- whole block wraps to 0.
example :
    let ff := Vector.replicate blocklen (0xff : UInt8)
    (CtrDrbg.inc { aes128NoDf with ctr_len := 4, ctr_len_ok := by decide } ff).toList
      = List.replicate 12 (0xff : UInt8) ‖ List.replicate 4 0
    ∧ CtrDrbg.inc aes128NoDf ff = Vector.replicate blocklen 0 := by
  decide +kernel

-- A request of more than 2^19 bits, and a request after `reseed_interval` requests, return no
-- bits.
example :
    generate (ctrDrbg aes128Df) ⟨default, 1⟩ (maxBytesPerRequest + 1) = none
    ∧ generate (ctrDrbg aes128Df) ⟨default, reseedInterval + 1⟩ 1 = none := by
  decide +kernel

end Spec.Drbg
