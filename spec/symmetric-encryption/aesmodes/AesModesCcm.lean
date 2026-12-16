module

public import Aes
public import ModesCcm

/-!
# AES-CCM

Sources:
- `aesCcmEncrypt`, `aesCcmDecrypt`: [NIST SP 800-38C §6.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=15)
  and [§6.2](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=16), with
  [FIPS 197](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=19) AES as the block cipher
  ([SP 800-38C §5.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=12))
-/

namespace Spec.AesModes

open Spec.Modes
open Spec.Aes (aes ValidNk)

public def aesCcmEncrypt (Nk : Nat) (key : Vector UInt8 (4 * Nk)) (N : List UInt8)
    (hN : nonceLenOk N.length) (A P : List UInt8)
    (hP : payloadLenFitsQ (qOfNonceLen N.length) P.length) (t : Nat)
    (ht : macBytesOk t := by decide) (hNk : ValidNk Nk := by decide) : List UInt8 :=
  ccmEncrypt (aes Nk key · hNk) N hN A P hP t ht

/-- `none` is `INVALID`. -/
public def aesCcmDecrypt (Nk : Nat) (key : Vector UInt8 (4 * Nk)) (N : List UInt8)
    (hN : nonceLenOk N.length) (A C : List UInt8) (t : Nat) (ht : macBytesOk t := by decide)
    (hNk : ValidNk Nk := by decide) : Option (List UInt8) :=
  ccmDecrypt (aes Nk key · hNk) N hN A C t ht

end Spec.AesModes
