module

public import Chacha
public import CeilDivTheorems
import all CeilDiv
import all Chacha
import all Poly1305
import all Block
import all Endian
import all Notation
import all Padding

/-!
# ChaCha20 and AEAD_CHACHA20_POLY1305: theorems and examples for `Chacha.lean`

Sources:
- Examples: §2.1, [§2.1.1](https://www.rfc-editor.org/rfc/rfc8439#section-2.1.1),
  [§2.2.1](https://www.rfc-editor.org/rfc/rfc8439#section-2.2.1),
  [§2.3.2](https://www.rfc-editor.org/rfc/rfc8439#section-2.3.2),
  [§2.4.2](https://www.rfc-editor.org/rfc/rfc8439#section-2.4.2),
  [§2.6.2](https://www.rfc-editor.org/rfc/rfc8439#section-2.6.2) and
  [§2.8.2](https://www.rfc-editor.org/rfc/rfc8439#section-2.8.2)
-/

namespace Spec.Chacha

open Spec.Notation

/-! ## Theorems -/

/-- With a tag of 16 bytes, decryption accepts exactly the outputs of encryption, and returns
their plaintext. -/
public theorem chacha20AeadDecrypt_eq_some_iff (key : Vector UInt8 32) (nonce : Vector UInt8 12)
    (aad ciphertext plaintext : List UInt8) (tag : Vector UInt8 16) :
    chacha20AeadDecrypt key nonce aad ciphertext tag.toList = some plaintext ↔
      chacha20AeadEncrypt key nonce aad plaintext = (ciphertext, tag) := by
  have htag (mac : Vector UInt8 16) : mac.toList.take 16 = tag.toList ↔ mac = tag := by
    rw [List.take_of_length_le (by simp), Vector.toList_inj]
  constructor
  · intro h
    simp only [chacha20AeadDecrypt, Vector.length_toList, htag] at h
    split at h
    · cases h
      simp_all [chacha20AeadEncrypt, chacha20Encrypt_chacha20Encrypt]
    · cases h
  · intro h
    simp only [chacha20AeadEncrypt, Prod.mk.injEq] at h
    obtain ⟨hc, ht⟩ := h
    subst hc
    simp [chacha20AeadDecrypt, htag, ht, chacha20Encrypt_chacha20Encrypt]
where
  /-- Encrypting the ciphertext gives back the plaintext. -/
  chacha20Encrypt_chacha20Encrypt (key : Vector UInt8 32) (counter : UInt32)
      (nonce : Vector UInt8 12) (plaintext : List UInt8) :
      chacha20Encrypt key counter nonce (chacha20Encrypt key counter nonce plaintext) =
        plaintext := by
    let keyStream (n : Nat) := (List.range ⌈n / 64⌉).flatMap fun j =>
      (chacha20Block key (counter + UInt32.ofNat j)
        (addToFirstWord nonce ((counter.toNat + j) / 2 ^ 32))).toList
    have e (input : List UInt8) : chacha20Encrypt key counter nonce input =
        List.zipWith (fun a b : UInt8 => a ⊕ b) input (keyStream input.length) := rfl
    have hkeyStream : plaintext.length ≤ (keyStream plaintext.length).length := by
      have := Spec.le_ceilDiv_mul plaintext.length 64 (by decide)
      simp only [keyStream, List.length_flatMap, Vector.length_toList, List.map_const',
        List.sum_replicate_nat, List.length_range]
      omega
    have hlength : (chacha20Encrypt key counter nonce plaintext).length = plaintext.length := by
      rw [e, List.length_zipWith]
      omega
    rw [e (chacha20Encrypt key counter nonce plaintext), hlength, e plaintext]
    apply List.ext_getElem (by simp only [List.length_zipWith]; omega)
    intro i _ _
    simp [UInt8.xor_assoc]

/-- The ciphertext has the length of the plaintext. -/
public theorem length_chacha20AeadEncrypt (key : Vector UInt8 32) (nonce : Vector UInt8 12)
    (aad plaintext : List UInt8) :
    (chacha20AeadEncrypt key nonce aad plaintext).1.length = plaintext.length := by
  have := Spec.le_ceilDiv_mul plaintext.length 64 (by decide)
  simp only [chacha20AeadEncrypt, chacha20Encrypt, List.length_zipWith, List.length_flatMap,
    Vector.length_toList, List.map_const', List.sum_replicate_nat, List.length_range]
  omega

/-! ## Examples -/

open Spec.Endian (leWords32 leFixedBytes)
open Spec.Poly1305 (poly1305Mac)

-- §2.1: the fourth line of the quarter round, `c += d; b ^= c; b <<<= 7`.
example : (0x77777777 : UInt32) + 0x01234567 = 0x789abcde
    ∧ ((0x01020304 : UInt32) ⊕ 0x789abcde) = 0x7998bfda
    ∧ ((0x7998bfda : UInt32) ⋘ 7) = 0xcc5fed3c := by
  decide

-- §2.1.1.
example :
    quarterRound (0x11111111, 0x01020304, 0x9b8d6f43, 0x01234567) =
      (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb) := by
  decide

-- §2.2.1: `QUARTERROUND(2, 7, 8, 13)` changes only the words 2, 7, 8 and 13.
example :
    quarterRoundAt
      #v[0x879531e0, 0xc5ecf37d, 0x516461b1, 0xc9a62f8a,
         0x44c20ef3, 0x3390af7f, 0xd9fc690b, 0x2a5f714c,
         0x53372767, 0xb00a5631, 0x974c541a, 0x359e9963,
         0x5c971061, 0x3d631689, 0x2098d9d6, 0x91dbd320] 2 7 8 13 =
      #v[0x879531e0, 0xc5ecf37d, 0xbdb886dc, 0xc9a62f8a,
         0x44c20ef3, 0x3390af7f, 0xd9fc690b, 0xcfacafd2,
         0xe46bea80, 0xb00a5631, 0x974c541a, 0x359e9963,
         0x5c971061, 0xccc07c79, 0x2098d9d6, 0x91dbd320] := by
  decide

/-! §2.3.2: the state after the key setup, after the 20 rounds and after the addition of the
initial state, and the serialized block. -/

example :
    let key : Vector UInt8 32 := Vector.ofFn fun i => UInt8.ofNat i
    let nonce : Vector UInt8 12 :=
      #v[0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00]
    let initial := initialState key 1 nonce
    let state := Nat.repeat innerBlock 10 initial
    initial = #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
                 0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c,
                 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c,
                 0x00000001, 0x09000000, 0x4a000000, 0x00000000]
      ∧ state = #v[0x837778ab, 0xe238d763, 0xa67ae21e, 0x5950bb2f,
                   0xc4f2d0c7, 0xfc62bb2f, 0x8fa018fc, 0x3f5ec7b7,
                   0x335271c2, 0xf29489f3, 0xeabda8fc, 0x82e46ebd,
                   0xd19c12b4, 0xb04e16de, 0x9e83d0cb, 0x4e3c50a2]
      ∧ (Vector.ofFn fun i => state[i] + initial[i]) =
          #v[0xe4e7f110, 0x15593bd1, 0x1fdd0f50, 0xc47120a3,
             0xc7f4d1c7, 0x0368c033, 0x9aaa2204, 0x4e6cd4c3,
             0x466482d2, 0x09aa9f07, 0x05d7c214, 0xa2028bd9,
             0xd19c12b5, 0xb94e16de, 0xe883d0cb, 0x4e3c50a2]
      ∧ chacha20Block key 1 nonce =
          #v[0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15, 0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20,
             0x71, 0xc4, 0xc7, 0xd1, 0xf4, 0xc7, 0x33, 0xc0, 0x68, 0x03, 0x04, 0x22, 0xaa, 0x9a,
             0xc3, 0xd4, 0x6c, 0x4e, 0xd2, 0x82, 0x64, 0x46, 0x07, 0x9f, 0xaa, 0x09, 0x14, 0xc2,
             0xd7, 0x05, 0xd9, 0x8b, 0x02, 0xa2, 0xb5, 0x12, 0x9c, 0xd1, 0xde, 0x16, 0x4e, 0xb9,
             0xcb, 0xd0, 0x83, 0xe8, 0xa2, 0x50, 0x3c, 0x4e] := by
  decide +kernel

-- §2.4.2: 114 bytes, so 14 bytes of the second keystream block are discarded.
example :
    let key : Vector UInt8 32 := Vector.ofFn fun i => UInt8.ofNat i
    let nonce : Vector UInt8 12 :=
      #v[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00]
    let plaintext := ("Ladies and Gentlemen of the class of '99: If I could offer you only " ++
      "one tip for the future, sunscreen would be it.").toUTF8.toList
    chacha20Encrypt key 1 nonce plaintext =
      [0x6e, 0x2e, 0x35, 0x9a, 0x25, 0x68, 0xf9, 0x80, 0x41, 0xba, 0x07, 0x28, 0xdd, 0x0d, 0x69,
       0x81, 0xe9, 0x7e, 0x7a, 0xec, 0x1d, 0x43, 0x60, 0xc2, 0x0a, 0x27, 0xaf, 0xcc, 0xfd, 0x9f,
       0xae, 0x0b, 0xf9, 0x1b, 0x65, 0xc5, 0x52, 0x47, 0x33, 0xab, 0x8f, 0x59, 0x3d, 0xab, 0xcd,
       0x62, 0xb3, 0x57, 0x16, 0x39, 0xd6, 0x24, 0xe6, 0x51, 0x52, 0xab, 0x8f, 0x53, 0x0c, 0x35,
       0x9f, 0x08, 0x61, 0xd8, 0x07, 0xca, 0x0d, 0xbf, 0x50, 0x0d, 0x6a, 0x61, 0x56, 0xa3, 0x8e,
       0x08, 0x8a, 0x22, 0xb6, 0x5e, 0x52, 0xbc, 0x51, 0x4d, 0x16, 0xcc, 0xf8, 0x06, 0x81, 0x8c,
       0xe9, 0x1a, 0xb7, 0x79, 0x37, 0x36, 0x5a, 0xf9, 0x0b, 0xbf, 0x74, 0xa3, 0x5b, 0xe6, 0xb4,
       0x0b, 0x8e, 0xed, 0xf2, 0x78, 0x5e, 0x42, 0x87, 0x4d] := by
  decide +kernel

-- Past the counter `2^32 − 1`, the counter carries into the first word of the nonce.
example :
    let key : Vector UInt8 32 := Vector.ofFn fun i => UInt8.ofNat i
    chacha20Encrypt key 0xffffffff (Vector.replicate 12 0) (List.replicate 128 0) =
      (chacha20Block key 0xffffffff (Vector.replicate 12 0)).toList
        ++ (chacha20Block key 0 ((Vector.replicate 12 0).set 0 1)).toList := by
  decide +kernel

-- §2.6.2.
example :
    let key : Vector UInt8 32 := Vector.ofFn fun i => UInt8.ofNat (0x80 + i.val)
    poly1305KeyGen key #v[0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07] =
      #v[0x8a, 0xd5, 0xa0, 0x8b, 0x90, 0x5f, 0x81, 0xcc, 0x81, 0x50, 0x40, 0x27, 0x4a, 0xb2, 0x94,
         0x71, 0xa8, 0x33, 0xb6, 0x37, 0xe3, 0xfd, 0x0d, 0xa5, 0x08, 0xdb, 0xb8, 0xe2, 0xfd, 0xd1,
         0xa6, 0x46] := by
  decide +kernel

/-! §2.8.2, and decryption with only the first byte of the tag and with one bit of the tag
changed. -/

example :
    let key : Vector UInt8 32 := Vector.ofFn fun i => UInt8.ofNat (0x80 + i.val)
    let nonce : Vector UInt8 12 :=
      #v[0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47]
    let aad : List UInt8 := [0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7]
    let plaintext := ("Ladies and Gentlemen of the class of '99: If I could offer you only " ++
      "one tip for the future, sunscreen would be it.").toUTF8.toList
    let ciphertext : List UInt8 :=
      [0xd3, 0x1a, 0x8d, 0x34, 0x64, 0x8e, 0x60, 0xdb, 0x7b, 0x86, 0xaf, 0xbc, 0x53, 0xef, 0x7e,
       0xc2, 0xa4, 0xad, 0xed, 0x51, 0x29, 0x6e, 0x08, 0xfe, 0xa9, 0xe2, 0xb5, 0xa7, 0x36, 0xee,
       0x62, 0xd6, 0x3d, 0xbe, 0xa4, 0x5e, 0x8c, 0xa9, 0x67, 0x12, 0x82, 0xfa, 0xfb, 0x69, 0xda,
       0x92, 0x72, 0x8b, 0x1a, 0x71, 0xde, 0x0a, 0x9e, 0x06, 0x0b, 0x29, 0x05, 0xd6, 0xa5, 0xb6,
       0x7e, 0xcd, 0x3b, 0x36, 0x92, 0xdd, 0xbd, 0x7f, 0x2d, 0x77, 0x8b, 0x8c, 0x98, 0x03, 0xae,
       0xe3, 0x28, 0x09, 0x1b, 0x58, 0xfa, 0xb3, 0x24, 0xe4, 0xfa, 0xd6, 0x75, 0x94, 0x55, 0x85,
       0x80, 0x8b, 0x48, 0x31, 0xd7, 0xbc, 0x3f, 0xf4, 0xde, 0xf0, 0x8e, 0x4b, 0x7a, 0x9d, 0xe5,
       0x76, 0xd2, 0x65, 0x86, 0xce, 0xc6, 0x4b, 0x61, 0x16]
    let tag : Vector UInt8 16 :=
      #v[0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a, 0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06,
         0x91]
    poly1305KeyGen key nonce =
        #v[0x7b, 0xac, 0x2b, 0x25, 0x2d, 0xb4, 0x47, 0xaf, 0x09, 0xb6, 0x7a, 0x55, 0xa4, 0xe9, 0x55,
           0x84, 0x0a, 0xe1, 0xd6, 0x73, 0x10, 0x75, 0xd9, 0xeb, 0x2a, 0x93, 0x75, 0x78, 0x3e, 0xd5,
           0x53, 0xff]
      ∧ macData aad ciphertext =
          aad ‖ List.replicate 4 0 ‖ ciphertext ‖ List.replicate 14 0 ‖
            [0x0c, 0, 0, 0, 0, 0, 0, 0, 0x72, 0, 0, 0, 0, 0, 0, 0]
      ∧ chacha20AeadEncrypt key nonce aad plaintext = (ciphertext, tag)
      ∧ chacha20AeadDecrypt key nonce aad ciphertext tag.toList = some plaintext
      ∧ chacha20AeadDecrypt key nonce aad ciphertext (tag.toList.take 1) = some plaintext
      ∧ chacha20AeadDecrypt key nonce aad ciphertext (tag.set 15 0x90).toList = none := by
  decide +kernel

end Spec.Chacha
