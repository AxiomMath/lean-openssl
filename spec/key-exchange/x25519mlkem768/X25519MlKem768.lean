module

public import MlKem
public import X25519
import all MlKem

/-!
# X25519MLKEM768

Sources: [RFC 10024](https://www.rfc-editor.org/rfc/rfc10024), the group X25519MLKEM768:
- `clientShareLength`, `clientShare`, `clientKeyGen`:
  [§4.1](https://www.rfc-editor.org/rfc/rfc10024#section-4.1)
- `serverShareLength`: [§4.2](https://www.rfc-editor.org/rfc/rfc10024#section-4.2)
- `sharedSecretLength`, `sharedSecret`: [§4.3](https://www.rfc-editor.org/rfc/rfc10024#section-4.3)
- `clientDecaps`: §4.2, the ciphertext length check, and §4.3, the all-zero check of the X25519
  secret

An abort is `none`, and the alert is not modelled.
-/

namespace Spec.X25519MlKem768

open Spec.Notation Spec.Fips203

public abbrev clientShareLength : Nat := ekLength ML_KEM_768 + 32

public abbrev serverShareLength : Nat := ciphertextLength ML_KEM_768 + 32

public abbrev sharedSecretLength : Nat := 32 + 32

/-- The ML-KEM-768 encapsulation key, then the X25519 share. -/
public def clientShare (ek : Vector UInt8 (ekLength ML_KEM_768)) (Y : Vector UInt8 32) :
    Vector UInt8 clientShareLength :=
  ek ‖ Y

/-- The ML-KEM shared secret, then the X25519 shared secret. -/
public def sharedSecret (K Kx : Vector UInt8 32) : Vector UInt8 sharedSecretLength := K ‖ Kx

/-- From the random `d`, `z` of `ML-KEM.KeyGen` and the X25519 private key `a`: the client's
share and its decapsulation key. -/
public def clientKeyGen (d z a : Vector UInt8 32) :
    Option (Vector UInt8 clientShareLength × Vector UInt8 (dkLength ML_KEM_768)) :=
  (KeyGen_internal ML_KEM_768 d z).map fun (ek, dk) => (clientShare ek (X25519.publicKey a), dk)

/-- The client's shared secret, from its decapsulation key `dk` and X25519 private key `a`. -/
public def clientDecaps (dk : Vector UInt8 (dkLength ML_KEM_768)) (a : Vector UInt8 32)
    (share : List UInt8) : Option (Vector UInt8 sharedSecretLength) :=
  if h : share.length = serverShareLength then
    let s : Vector UInt8 serverShareLength := ⟨share.toArray, by simp [h]⟩
    let c := subarray s 0 (ciphertextLength ML_KEM_768) (by unfold serverShareLength; omega)
    let Y := subarray s (ciphertextLength ML_KEM_768) 32 (by unfold serverShareLength; omega)
    do
      let K ← Decaps ML_KEM_768 dk.toList c.toList
      let Kx := X25519.sharedSecret a Y
      if X25519.isAllZero Kx then none else some (sharedSecret K Kx)
  else none

end Spec.X25519MlKem768
