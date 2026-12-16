module

public import Aes
public import ModesGcm

/-!
# AES-GCM

Sources:
- `aesGcmEncrypt`: [NIST SP 800-38D §7.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=22),
  Algorithm 4, with [FIPS 197](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=19)
  AES as the block cipher ([SP 800-38D §5.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=15)).
  The output is `C ‖ T`, as in
  [RFC 5116 §5.1](https://www.rfc-editor.org/rfc/rfc5116#section-5.1).
- `aesGcmDecrypt`: [NIST SP 800-38D §7.2](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=24),
  Algorithm 5, on `C ‖ T` with the tag lengths of
  `ModesGcm`. The AEAD profiles in RFC 5116 [§5.1](https://www.rfc-editor.org/rfc/rfc5116#section-5.1)–[§5.2](https://www.rfc-editor.org/rfc/rfc5116#section-5.2) use 16-byte tags.
-/

namespace Spec.AesModes

open Spec.Modes
open Spec.Aes (aes ValidNk)

public def aesGcmEncrypt (Nk : Nat) (key : Vector UInt8 (4 * Nk)) (IV : List UInt8)
    (hIV : ivLenOk IV.length) (A P : List UInt8) (t : Nat) (ht : tagBytesOk t := by decide)
    (hNk : ValidNk Nk := by decide) : List UInt8 :=
  let CT := gcmAe (aes Nk key · hNk) IV hIV A P t ht
  CT.1 ++ CT.2

/-- `none` is `FAIL`. -/
public def aesGcmDecrypt (Nk : Nat) (key : Vector UInt8 (4 * Nk)) (IV : List UInt8)
    (hIV : ivLenOk IV.length) (A CT : List UInt8) (t : Nat) (ht : tagBytesOk t := by decide)
    (hNk : ValidNk Nk := by decide) : Option (List UInt8) :=
  if CT.length < t then none
  else gcmAd (aes Nk key · hNk) IV hIV A (CT.take (CT.length - t)) (CT.drop (CT.length - t)) t ht

end Spec.AesModes
