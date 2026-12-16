module

public import X25519MlKem768
public import MlKemTheorems
import all MlKem
import all MlKemAuxiliary
import all X25519MlKem768
import all Block
import all CeilDiv
import all Curve25519
import all Endian
import all Notation
import all Padding
import all Sha3
import all X25519
import all MlKemTheorems

/-!
# X25519MLKEM768: theorems and examples for `X25519MlKem768.lean`
-/

namespace Spec.X25519MlKem768

open Spec.Notation Spec.Fips203

/-! ## The server's side

The theorem checks the client's side against the server's, which the TLS client does not do.

Sources: [RFC 10024](https://www.rfc-editor.org/rfc/rfc10024):
- `serverShare`, `serverEncaps`: [§4.2](https://www.rfc-editor.org/rfc/rfc10024#section-4.2),
  with the encapsulation key check, and
  [§4.3](https://www.rfc-editor.org/rfc/rfc10024#section-4.3), the all-zero check of the X25519
  secret
-/

/-- The ML-KEM ciphertext, then the X25519 share. -/
public def serverShare (c : Vector UInt8 (ciphertextLength ML_KEM_768)) (Y : Vector UInt8 32) :
    Vector UInt8 serverShareLength :=
  c ‖ Y

/-- The server's share and shared secret, from the random `m` of `ML-KEM.Encaps` and the X25519
private key `b`. -/
public def serverEncaps (share : List UInt8) (m b : Vector UInt8 32) :
    Option (Vector UInt8 serverShareLength × Vector UInt8 sharedSecretLength) :=
  if h : share.length = clientShareLength then
    let s : Vector UInt8 clientShareLength := ⟨share.toArray, by simp [h]⟩
    let ek := subarray s 0 (ekLength ML_KEM_768) (by unfold clientShareLength; omega)
    let Y := subarray s (ekLength ML_KEM_768) 32 (by unfold clientShareLength; omega)
    do
      let (K, c) ← Encaps ML_KEM_768 ek.toList m
      let Kx := X25519.sharedSecret b Y
      if X25519.isAllZero Kx then none
      else some (serverShare c (X25519.publicKey b), sharedSecret K Kx)
  else none

/-! ## Theorems -/

/-- The client and the server get the same secret, for small noise and equal X25519 secrets. -/
public theorem clientDecaps_serverEncaps (d z a m b : Vector UInt8 32)
    (S : Vector UInt8 clientShareLength) (dk : Vector UInt8 (dkLength ML_KEM_768))
    (hkg : clientKeyGen d z a = some (S, dk))
    (T : Vector UInt8 serverShareLength) (ss : Vector UInt8 sharedSecretLength)
    (hen : serverEncaps S.toList m b = some (T, ss))
    (hnoise : ∀ c : Vector UInt8 (ciphertextLength ML_KEM_768),
      T = serverShare c (X25519.publicKey b) →
      NoiseSmall (KPKE.decryptionValue ML_KEM_768
        (subarray dk 0 (384 * ML_KEM_768.k) (by unfold dkLength; omega)) c -
        (ByteDecode 1 m).map (Decompress 1)))
    (hx : X25519.sharedSecret a (X25519.publicKey b) = X25519.sharedSecret b (X25519.publicKey a)) :
    clientDecaps dk a T.toList = some ss := by
  -- A share `x ‖ Y` read back as a list splits into `x` and `Y`.
  have split_share : ∀ {n : Nat} (x : Vector UInt8 n) (Y : Vector UInt8 32),
      subarray (⟨(x ‖ Y).toList.toArray, by simp⟩ : Vector UInt8 (n + 32)) 0 n (by omega) = x
        ∧ subarray (⟨(x ‖ Y).toList.toArray, by simp⟩ : Vector UInt8 (n + 32)) n 32
          (by omega) = Y := by
    intro n x Y
    constructor <;> apply Vector.ext <;> intro i hi <;>
      simp [subarray]
  unfold clientKeyGen at hkg
  cases hk : KeyGen_internal ML_KEM_768 d z with
  | none => rw [hk] at hkg; cases hkg
  | some p =>
    obtain ⟨ek, dk'⟩ := p
    rw [hk] at hkg
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkg
    obtain ⟨rfl, rfl⟩ := hkg
    unfold serverEncaps clientShare at hen
    rw [dite_eq_left (by simp)] at hen
    dsimp only at hen
    rw [(split_share ek _).1, (split_share ek _).2] at hen
    cases hE : Encaps ML_KEM_768 ek.toList m with
    | none => rw [hE] at hen; cases hen
    | some Kc =>
      obtain ⟨K, c⟩ := Kc
      rw [hE] at hen
      simp only [Option.bind_eq_bind, Option.bind_some] at hen
      split at hen
      · cases hen
      · rename_i hz
        simp only [Option.some.injEq, Prod.mk.injEq] at hen
        obtain ⟨rfl, rfl⟩ := hen
        unfold clientDecaps serverShare
        rw [dite_eq_left (by simp)]
        dsimp only
        rw [(split_share c _).1, (split_share c _).2,
          Decaps_Encaps ML_KEM_768 d z m ek _ hk K c hE (hnoise c rfl), hx]
        simp [hz]

/-! ## Examples -/

-- §4.1 to §4.3: the client share is 1184 + 32 bytes, the server share 1088 + 32, the secret 64.
example : ekLength ML_KEM_768 = 1184 ∧ clientShareLength = 1216
    ∧ ciphertextLength ML_KEM_768 = 1088 ∧ serverShareLength = 1120 ∧ sharedSecretLength = 64 := by
  decide

-- A server share of 1088 bytes, an ML-KEM ciphertext without the X25519 share, fails the length
-- check.
example (dk : Vector UInt8 (dkLength ML_KEM_768)) (a : Vector UInt8 32) :
    clientDecaps dk a (List.replicate 1088 0) = none := by
  unfold clientDecaps
  rw [dite_eq_right (by rw [List.length_replicate]; decide)]

end Spec.X25519MlKem768
