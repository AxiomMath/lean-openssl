module

public import AesModesGcm
public import ModesGcmTheorems
import all Aes
import all AesModesGcm
import all Modes
import all ModesGcm
import all Block
import all CeilDiv
import all Endian
import all Padding
import all ModesGcmTheorems
import all ModesTheorems

/-!
# AES-GCM: theorems and examples for `AesModesGcm.lean`

Sources:
- Examples: Test Cases 2 and 4 of Appendix B of McGrew and Viega,
  [The Galois/Counter Mode of Operation (GCM)](https://web.archive.org/web/2016/http://csrc.nist.gov/groups/ST/toolkit/BCM/documents/proposedmodes/gcm/gcm-revised-spec.pdf),
  the paper SP 800-38D cites as Ref. [6]
-/

namespace Spec.AesModes

open Spec.Modes
open Spec.Aes (aes ValidNk)

/-! ## Theorems -/

/-- AES-GCM decryption returns the plaintext of AES-GCM encryption. -/
public theorem aesGcmDecrypt_aesGcmEncrypt {Nk : Nat} (key : Vector UInt8 (4 * Nk)) (hNk : ValidNk Nk)
    (IV : List UInt8) (hIV : ivLenOk IV.length) (A P : List UInt8) {t : Nat} (ht : tagBytesOk t) :
    aesGcmDecrypt Nk key IV hIV A (aesGcmEncrypt Nk key IV hIV A P t ht hNk) t ht hNk = some P := by
  have h := gcmAe_length (aes Nk key · hNk) IV hIV A P t ht
  have hl : (aesGcmEncrypt Nk key IV hIV A P t ht hNk).length = P.length + t := by
    simp only [aesGcmEncrypt, List.length_append, h.1, h.2]
  unfold aesGcmDecrypt
  split
  · omega
  rw [hl, Nat.add_sub_cancel]
  simp only [aesGcmEncrypt, List.take_left' h.1, List.drop_left' h.1]
  exact gcmAd_gcmAe _ IV hIV A P t ht

/-- AES-GCM decryption accepts exactly the outputs of AES-GCM encryption, and returns their
plaintext. -/
public theorem aesGcmDecrypt_eq_some_iff {Nk : Nat} (key : Vector UInt8 (4 * Nk))
    (hNk : ValidNk Nk) (IV : List UInt8) (hIV : ivLenOk IV.length) (A CT P : List UInt8)
    {t : Nat} (ht : tagBytesOk t) :
    aesGcmDecrypt Nk key IV hIV A CT t ht hNk = some P ↔
      aesGcmEncrypt Nk key IV hIV A P t ht hNk = CT := by
  constructor
  · intro h
    unfold aesGcmDecrypt at h
    split at h
    · cases h
    · have h' := (gcmAd_eq_some_iff _ IV hIV A _ _ P t ht).mp h
      simp only [aesGcmEncrypt, h', List.take_append_drop]
  · rintro rfl
    exact aesGcmDecrypt_aesGcmEncrypt key hNk IV hIV A P ht

/-- `C ‖ T` is `len(P) + t` bytes. -/
public theorem aesGcmEncrypt_length {Nk : Nat} (key : Vector UInt8 (4 * Nk)) (hNk : ValidNk Nk)
    (IV : List UInt8) (hIV : ivLenOk IV.length) (A P : List UInt8) {t : Nat} (ht : tagBytesOk t) :
    (aesGcmEncrypt Nk key IV hIV A P t ht hNk).length = P.length + t := by
  have h := gcmAe_length (aes Nk key · hNk) IV hIV A P t ht
  simp only [aesGcmEncrypt, List.length_append, h.1, h.2]

/-! ## Examples -/

-- Test Case 2: the zero key and IV, one zero block of `P`, no `A`.
example :
    let CT : List UInt8 :=
      [0x03, 0x88, 0xda, 0xce, 0x60, 0xb6, 0xa3, 0x92, 0xf3, 0x28, 0xc2, 0xb9,
       0x71, 0xb2, 0xfe, 0x78, 0xab, 0x6e, 0x47, 0xd4, 0x2c, 0xec, 0x13, 0xbd,
       0xf5, 0x3a, 0x67, 0xb2, 0x12, 0x57, 0xbd, 0xdf]
    aesGcmEncrypt 4 (Vector.replicate 16 0) (List.replicate 12 0) (by decide) []
        (List.replicate 16 0) 16 = CT
      ∧ aesGcmDecrypt 4 (Vector.replicate 16 0) (List.replicate 12 0) (by decide) [] CT 16
        = some (List.replicate 16 0) := by
  decide +kernel

-- Test Case 4: `A` of 20 bytes and `P` of 60 bytes, so both end in a partial block.
example :
    let key : Vector UInt8 16 := #v[0xfe, 0xff, 0xe9, 0x92, 0x86, 0x65, 0x73, 0x1c,
                                    0x6d, 0x6a, 0x8f, 0x94, 0x67, 0x30, 0x83, 0x08]
    let IV : List UInt8 := [0xca, 0xfe, 0xba, 0xbe, 0xfa, 0xce, 0xdb, 0xad, 0xde, 0xca, 0xf8, 0x88]
    let A : List UInt8 :=
      [0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef, 0xfe, 0xed, 0xfa, 0xce,
       0xde, 0xad, 0xbe, 0xef, 0xab, 0xad, 0xda, 0xd2]
    let P : List UInt8 :=
      [0xd9, 0x31, 0x32, 0x25, 0xf8, 0x84, 0x06, 0xe5, 0xa5, 0x59, 0x09, 0xc5,
       0xaf, 0xf5, 0x26, 0x9a, 0x86, 0xa7, 0xa9, 0x53, 0x15, 0x34, 0xf7, 0xda,
       0x2e, 0x4c, 0x30, 0x3d, 0x8a, 0x31, 0x8a, 0x72, 0x1c, 0x3c, 0x0c, 0x95,
       0x95, 0x68, 0x09, 0x53, 0x2f, 0xcf, 0x0e, 0x24, 0x49, 0xa6, 0xb5, 0x25,
       0xb1, 0x6a, 0xed, 0xf5, 0xaa, 0x0d, 0xe6, 0x57, 0xba, 0x63, 0x7b, 0x39]
    let CT : List UInt8 :=
      [0x42, 0x83, 0x1e, 0xc2, 0x21, 0x77, 0x74, 0x24, 0x4b, 0x72, 0x21, 0xb7,
       0x84, 0xd0, 0xd4, 0x9c, 0xe3, 0xaa, 0x21, 0x2f, 0x2c, 0x02, 0xa4, 0xe0,
       0x35, 0xc1, 0x7e, 0x23, 0x29, 0xac, 0xa1, 0x2e, 0x21, 0xd5, 0x14, 0xb2,
       0x54, 0x66, 0x93, 0x1c, 0x7d, 0x8f, 0x6a, 0x5a, 0xac, 0x84, 0xaa, 0x05,
       0x1b, 0xa3, 0x0b, 0x39, 0x6a, 0x0a, 0xac, 0x97, 0x3d, 0x58, 0xe0, 0x91,
       0x5b, 0xc9, 0x4f, 0xbc, 0x32, 0x21, 0xa5, 0xdb, 0x94, 0xfa, 0xe9, 0x5a,
       0xe7, 0x12, 0x1a, 0x47]
    aesGcmEncrypt 4 key IV (by decide) A P 16 = CT
      ∧ aesGcmDecrypt 4 key IV (by decide) A CT 16 = some P := by
  decide +kernel

-- `FAIL` for Test Case 2 with the last tag byte changed, and for an input shorter than the tag.
example : aesGcmDecrypt 4 (Vector.replicate 16 0) (List.replicate 12 0) (by decide) []
      ([0x03, 0x88, 0xda, 0xce, 0x60, 0xb6, 0xa3, 0x92, 0xf3, 0x28, 0xc2, 0xb9,
        0x71, 0xb2, 0xfe, 0x78, 0xab, 0x6e, 0x47, 0xd4, 0x2c, 0xec, 0x13, 0xbd,
        0xf5, 0x3a, 0x67, 0xb2, 0x12, 0x57, 0xbd, 0xde]) 16 = none
    ∧ aesGcmDecrypt 4 (Vector.replicate 16 0) (List.replicate 12 0) (by decide) []
        (List.replicate 15 0) 16 = none := by
  decide +kernel

end Spec.AesModes
