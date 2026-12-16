module

public import AesModesCcm
public import ModesCcmTheorems
import all Aes
import all AesModesCcm
import all Block
import all CeilDiv
import all Endian
import all Modes
import all ModesCcm
import all Padding
import all ModesTheorems

/-!
# AES-CCM: theorems and examples for `AesModesCcm.lean`

Sources:
- Examples: SP 800-38C Appendix C, Examples 1 and 2
-/

namespace Spec.AesModes

open Spec.Modes
open Spec.Aes (ValidNk)

/-! ## Theorems -/

/-- AES-CCM decryption returns the payload of AES-CCM encryption, for a payload that fits `q`. -/
public theorem aesCcmDecrypt_aesCcmEncrypt {Nk : Nat} (key : Vector UInt8 (4 * Nk)) (hNk : ValidNk Nk)
    (N : List UInt8) (hN : nonceLenOk N.length) (A P : List UInt8) {t : Nat} (ht : macBytesOk t)
    (hq : payloadLenFitsQ (qOfNonceLen N.length) P.length = true) :
    aesCcmDecrypt Nk key N hN A (aesCcmEncrypt Nk key N hN A P hq t ht hNk) t ht hNk = some P :=
  ccmDecrypt_ccmEncrypt _ N hN A P t ht hq

/-- AES-CCM decryption accepts exactly the outputs of AES-CCM encryption, and returns their
payload. -/
public theorem aesCcmDecrypt_eq_some_iff {Nk : Nat} (key : Vector UInt8 (4 * Nk))
    (hNk : ValidNk Nk) (N : List UInt8) (hN : nonceLenOk N.length) (A C P : List UInt8) {t : Nat}
    (ht : macBytesOk t) :
    aesCcmDecrypt Nk key N hN A C t ht hNk = some P ↔
      ∃ hq, aesCcmEncrypt Nk key N hN A P hq t ht hNk = C :=
  ccmDecrypt_eq_some_iff _ N hN A C P t ht

/-- The ciphertext is `Plen + Tlen` bytes. -/
public theorem aesCcmEncrypt_length {Nk : Nat} (key : Vector UInt8 (4 * Nk)) (hNk : ValidNk Nk)
    (N : List UInt8) (hN : nonceLenOk N.length) (A P : List UInt8)
    (hq : payloadLenFitsQ (qOfNonceLen N.length) P.length = true) {t : Nat} (ht : macBytesOk t) :
    (aesCcmEncrypt Nk key N hN A P hq t ht hNk).length = P.length + t :=
  ccmEncrypt_length _ N hN A P hq t ht

/-! ## Examples -/

open Spec.Aes (aes ValidNk)

-- Example 1: a 7-byte `N`, a 4-byte tag.
example :
    let key : Vector UInt8 16 := #v[0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47,
                                    0x48, 0x49, 0x4a, 0x4b, 0x4c, 0x4d, 0x4e, 0x4f]
    let N : List UInt8 := [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16]
    let A : List UInt8 := [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07]
    let P : List UInt8 := [0x20, 0x21, 0x22, 0x23]
    let C : List UInt8 := [0x71, 0x62, 0x01, 0x5b, 0x4d, 0xac, 0x25, 0x5d]
    aesCcmEncrypt 4 key N (by decide) A P (by decide) 4 = C
      ∧ aesCcmDecrypt 4 key N (by decide) A C 4 = some P
    := by
  decide +kernel

-- Example 2: an 8-byte `N`, a 6-byte tag, one block of `A` and of `P`.
example :
    let key : Vector UInt8 16 := #v[0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47,
                                    0x48, 0x49, 0x4a, 0x4b, 0x4c, 0x4d, 0x4e, 0x4f]
    let N : List UInt8 := [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]
    let A : List UInt8 := [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
                           0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f]
    let P : List UInt8 := [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27,
                           0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f]
    let C : List UInt8 :=
      [0xd2, 0xa1, 0xf0, 0xe0, 0x51, 0xea, 0x5f, 0x62, 0x08, 0x1a, 0x77, 0x92,
       0x07, 0x3d, 0x59, 0x3d, 0x1f, 0xc6, 0x4f, 0xbf, 0xac, 0xcd]
    aesCcmEncrypt 4 key N (by decide) A P (by decide) 6 = C
      ∧ aesCcmDecrypt 4 key N (by decide) A C 6 = some P
    := by
  decide +kernel

-- `INVALID` for Example 1 with the last byte changed.
example : aesCcmDecrypt 4 #v[0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47,
                             0x48, 0x49, 0x4a, 0x4b, 0x4c, 0x4d, 0x4e, 0x4f]
      [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16] (by decide)
      [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07]
      [0x71, 0x62, 0x01, 0x5b, 0x4d, 0xac, 0x25, 0x5c] 4 = none := by
  decide +kernel

end Spec.AesModes
