module

public import tls.Records.Protection
public import tls.Wire.PresentationTheorems
public import AesModesGcmTheorems
public import AesModesCcmTheorems
public import ChachaTheorems
import all Aes
import all AesModesCcm
import all AesModesGcm
import all ModesCcm
import all ModesGcm
import all tls.KeySchedule
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Records.Protection
import all Block
import all CeilDiv
import all Chacha
import all Endian
import all Hkdf
import all Hmac
import all Modes
import all Notation
import all Padding
import all Poly1305
import all Sha2
import all ModesGcmTheorems
import all ModesTheorems

/-!
# The TLS 1.3 record layer: theorems and examples for `Protection.lean`

Sources:
- Examples: [RFC 8448 §3](https://www.rfc-editor.org/rfc/rfc8448#section-3)
-/

namespace Spec.Tlsrecord

open Spec.Notation
open Spec.Tlsext
open Spec.Tls13 (Suite Aead)

/-! ## Theorems -/

instance : LawfulCodec Header :=
  LawfulCodec.ofFields (β := Header) (fun h => (h.type, h.legacy_record_version, h.length))
    (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun _ => rfl) (fun _ => rfl)

/-- The records that `unprotect` reads as `p` are exactly the records that `protect` writes for
`p`, with the same key, IV and sequence number. So a record that was forged or altered in transit
either fails authentication or reads as other content. The receiver allows more padding than the
sender, hence the size condition. -/
public theorem protect_eq_some_iff (s : Suite) (key iv : List UInt8) (hiv : 8 ≤ iv.length)
    (seq : UInt64) (record : List UInt8) (p : TLSInnerPlaintext) :
    protect s key iv hiv seq p.type p.content p.length_of_padding = some record ↔
      unprotect s key iv hiv seq record = .ok p
        ∧ p.content.length + p.length_of_padding ≤ maxPlaintextLength := by
  constructor
  · intro h
    obtain ⟨content, type, length_of_padding⟩ := p
    dsimp only at h ⊢
    have hfit : content.length + length_of_padding ≤ maxPlaintextLength := by
      refine Nat.le_of_not_lt fun hc => ?_
      have hpad : maxPlaintextLength + 1 < content.length + 1 + length_of_padding := by omega
      unfold protect at h
      simp only [hpad, ↓reduceIte, ite_self, reduceCtorEq] at h
    refine ⟨?_, hfit⟩
    have aeadDecrypt_aeadEncrypt (aead : Aead) (key nonce additional_data plaintext
        ciphertext : List UInt8)
        (h : aeadEncrypt aead key nonce additional_data plaintext = some ciphertext) :
        aeadDecrypt aead key nonce additional_data ciphertext = some plaintext
          ∧ ciphertext.length = plaintext.length + tagLength aead := by
      unfold aeadEncrypt at h
      unfold aeadDecrypt
      cases hn : Codec.decodeExact (α := Vector UInt8 12) nonce with
      | none => cases aead <;> simp [hn] at h
      | some n =>
        cases aead
        case aes128Gcm | aes256Gcm =>
          simp only [hn, Option.map_eq_some_iff] at h
          obtain ⟨k, hk, rfl⟩ := h
          simp only [hk, Option.bind_some]
          first
            | exact ⟨Spec.AesModes.aesGcmDecrypt_aesGcmEncrypt (Nk := 4) k (by decide) _ _ _ _
                (by decide), Spec.AesModes.aesGcmEncrypt_length (Nk := 4) k (by decide) _ _ _ _
                (by decide)⟩
            | exact ⟨Spec.AesModes.aesGcmDecrypt_aesGcmEncrypt (Nk := 8) k (by decide) _ _ _ _
                (by decide), Spec.AesModes.aesGcmEncrypt_length (Nk := 8) k (by decide) _ _ _ _
                (by decide)⟩
        case chacha20Poly1305 =>
          simp only [hn, Option.map_eq_some_iff] at h
          obtain ⟨k, hk, rfl⟩ := h
          have hl := Spec.Chacha.length_chacha20AeadEncrypt k n additional_data plaintext
          have hlen : ((Spec.Chacha.chacha20AeadEncrypt k n additional_data plaintext).1
              ‖ (Spec.Chacha.chacha20AeadEncrypt k n additional_data plaintext).2.toList).length
              = plaintext.length + 16 := by
            simp [hl]
          refine ⟨?_, hlen⟩
          have htag : Codec.decodeExact (α := Vector UInt8 16)
              (Spec.Chacha.chacha20AeadEncrypt k n additional_data plaintext).2.toList
              = some (Spec.Chacha.chacha20AeadEncrypt k n additional_data plaintext).2 :=
            (LawfulCodec.decodeExact_eq_some_iff _ _).2 rfl
          simp only [hk, Option.bind_some, hlen, Nat.add_sub_cancel]
          rw [← hl, List.drop_left, List.take_left, htag, Option.bind_some]
          exact (Spec.Chacha.chacha20AeadDecrypt_eq_some_iff k n additional_data _ _ _).2 rfl
        case aes128Ccm | aes128Ccm8 =>
          simp only [hn, Option.bind_eq_some_iff] at h
          obtain ⟨k, hk, h⟩ := h
          split at h
          · rename_i hq
            cases h
            have hq' : Spec.Modes.payloadLenFitsQ (Spec.Modes.qOfNonceLen n.toList.length)
                plaintext.length = true := by
              simpa [Spec.Modes.qOfNonceLen] using hq
            simp only [hk, Option.bind_some]
            first
              | exact ⟨Spec.AesModes.aesCcmDecrypt_aesCcmEncrypt (Nk := 4) k (by decide) _ _ _ _
                  (by decide) hq', Spec.AesModes.aesCcmEncrypt_length (Nk := 4) k (by decide) _ _ _
                  _ hq' (by decide)⟩
          · cases h
    unfold protect at h
    split at h
    · cases h
    rename_i htype
    split at h
    · cases h
    rename_i hempty
    split at h
    · cases h
    rename_i hlen
    split at h
    · cases h
    split at h
    · cases h
    rename_i hseq
    unfold sealRecord at h
    dsimp only at h
    split at h
    · cases h
    rename_i hmax
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hdec, hclen⟩ := aeadDecrypt_aeadEncrypt _ _ _ _ _ _ hc
    have hty : type ≠ 0 := by
      intro h0
      simp [protectedContentTypes, h0, ContentType.alert, ContentType.handshake,
        ContentType.application_data] at htype
    have hsplit : innerSplit (innerPlaintext content type length_of_padding)
        = some ⟨content, type, length_of_padding⟩ := by
      have hz : ∀ (n : Nat) (l : List UInt8),
          (List.replicate n (0 : UInt8) ++ l).dropWhile (· == 0) = l.dropWhile (· == 0) := by
        intro n l
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, ih]
      have hrev : (innerPlaintext content type length_of_padding).reverse
          = List.replicate length_of_padding 0 ++ (type :: content.reverse) := by
        simp [innerPlaintext, List.reverse_append, List.reverse_replicate]
      unfold innerSplit
      rw [hrev, hz, List.dropWhile_cons]
      simp [hty, innerPlaintext]
    have hL : (UInt16.ofNat ((innerPlaintext content type length_of_padding).length
        + tagLength s.aead)).toNat = c.length := by
      simp only [maxCiphertextLength] at hmax
      rw [hclen, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have htag : ¬c.length < tagLength s.aead + 1 := by
      simp [hclen, innerPlaintext]; omega
    unfold unprotect headerAlert
    rw [(LawfulCodec.decode_eq_some_iff _ _ _).2 rfl]
    rw [← hclen] at hmax
    simp only [hL, ne_eq, not_true_eq_false, ↓reduceIte, hmax, hdec, hsplit, hlen, htype, hempty,
      htag, List.mem_singleton]
    exact ite_eq_right_iff.2 (fun h => absurd h hseq)
  · rintro ⟨h, hfit⟩
    have aeadEncrypt_of_aeadDecrypt (aead : Aead) (key nonce additional_data ciphertext
        plaintext : List UInt8)
        (h : aeadDecrypt aead key nonce additional_data ciphertext = some plaintext) :
        aeadEncrypt aead key nonce additional_data plaintext = some ciphertext
          ∧ ciphertext.length = plaintext.length + tagLength aead := by
      unfold aeadDecrypt at h
      unfold aeadEncrypt
      cases hn : Codec.decodeExact (α := Vector UInt8 12) nonce with
      | none => cases aead <;> simp [hn] at h
      | some n =>
        cases aead
        case aes128Gcm =>
          simp only [hn, Option.bind_eq_some_iff] at h
          obtain ⟨k, hk, h⟩ := h
          have he := (Spec.AesModes.aesGcmDecrypt_eq_some_iff (Nk := 4) k (by decide) _ _ _ _ _
            (by decide)).1 h
          refine ⟨by simp [hk, he], ?_⟩
          rw [← he, Spec.AesModes.aesGcmEncrypt_length (Nk := 4) k (by decide) _ _ _ _
            (by decide)]
          rfl
        case aes256Gcm =>
          simp only [hn, Option.bind_eq_some_iff] at h
          obtain ⟨k, hk, h⟩ := h
          have he := (Spec.AesModes.aesGcmDecrypt_eq_some_iff (Nk := 8) k (by decide) _ _ _ _ _
            (by decide)).1 h
          refine ⟨by simp [hk, he], ?_⟩
          rw [← he, Spec.AesModes.aesGcmEncrypt_length (Nk := 8) k (by decide) _ _ _ _
            (by decide)]
          rfl
        case chacha20Poly1305 =>
          simp only [hn, Option.bind_eq_some_iff] at h
          obtain ⟨k, hk, tag, htag, h⟩ := h
          have he := (Spec.Chacha.chacha20AeadDecrypt_eq_some_iff k n additional_data _ _ _).1 h
          have hl := Spec.Chacha.length_chacha20AeadEncrypt k n additional_data plaintext
          have ht : tag.toList = ciphertext.drop (ciphertext.length - 16) :=
            (LawfulCodec.decodeExact_eq_some_iff _ _).1 htag
          have ht16 := congrArg List.length ht
          rw [he] at hl
          simp only [Vector.length_toList, List.length_drop, List.length_take] at ht16 hl
          refine ⟨?_, by simp [tagLength]; omega⟩
          simp only [hk, he, Option.map_some, ht]
          exact congrArg some (List.take_append_drop _ _)
        case aes128Ccm | aes128Ccm8 =>
          simp only [hn, Option.bind_eq_some_iff] at h
          obtain ⟨k, hk, h⟩ := h
          obtain ⟨hq, he⟩ := (Spec.AesModes.aesCcmDecrypt_eq_some_iff (Nk := 4) k (by decide)
            _ _ _ _ _ (by decide)).1 h
          have hq' : Spec.Modes.payloadLenFitsQ 3 plaintext.length = true := by
            simpa [Spec.Modes.qOfNonceLen] using hq
          refine ⟨by simp only [hk, Option.bind_some, hq', dite_true]; exact congrArg some he,
            ?_⟩
          rw [← he, Spec.AesModes.aesCcmEncrypt_length (Nk := 4) k (by decide) _ _ _ _ hq
            (by decide)]
          rfl
    unfold unprotect at h
    split at h
    · cases h
    rename_i header enc hdec
    split at h
    · cases h
    rename_i hlen
    split at h
    · cases h
    rename_i halert
    split at h
    · cases h
    split at h
    · cases h
    rename_i hseq
    split at h
    · cases h
    rename_i inner hinner
    split at h
    · cases h
    rename_i hsplit
    split at h
    · cases h
    rename_i hmax
    split at h
    · cases h
    rename_i htype
    split at h
    · cases h
    rename_i hempty
    cases h
    obtain ⟨henc, hclen⟩ := aeadEncrypt_of_aeadDecrypt _ _ _ _ _ _ hinner
    -- `inner` is `p.content ‖ [p.type] ‖ 0 … 0`.
    have hinner_eq : innerPlaintext p.content p.type p.length_of_padding = inner := by
      unfold innerSplit at hsplit
      split at hsplit
      · cases hsplit
      rename_i type rest hdrop
      cases hsplit
      have hzeros : inner.reverse.takeWhile (· == 0)
          = List.replicate (inner.reverse.takeWhile (· == 0)).length 0 :=
        List.eq_replicate_iff.2 ⟨rfl, fun b hb => by
          simpa using List.all_eq_true.1 List.all_takeWhile b hb⟩
      have hrev := List.takeWhile_append_dropWhile (p := (· == 0)) (l := inner.reverse)
      rw [hdrop, hzeros] at hrev
      have hn := congrArg List.length hrev
      simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_reverse] at hn
      rw [← List.reverse_reverse inner, ← hrev]
      simp only [innerPlaintext, List.reverse_append, List.reverse_cons, List.reverse_replicate,
        List.append_assoc, List.singleton_append]
      congr 3
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_replicate]
      omega
    have hhead : header.type = ContentType.application_data
        ∧ header.legacy_record_version = ProtocolVersion.tls1_2
        ∧ header.length.toNat ≤ maxCiphertextLength := by
      unfold headerAlert at halert
      split at halert
      · cases halert
      rename_i ht
      split at halert
      · cases halert
      rename_i hv
      split at halert
      · cases halert
      rename_i hl
      simp only [List.mem_singleton, Decidable.not_not] at ht hv
      exact ⟨ht, hv, Nat.le_of_not_lt hl⟩
    rw [LawfulCodec.decode_eq_some_iff] at hdec
    subst hdec
    have hlen' : header.length.toNat = enc.length := Decidable.not_not.1 hlen
    have hL : inner.length + tagLength s.aead = enc.length := by omega
    have hheader : (⟨ContentType.application_data, ProtocolVersion.tls1_2,
        UInt16.ofNat (inner.length + tagLength s.aead)⟩ : Header) = header := by
      obtain ⟨ht, hv, -⟩ := hhead
      cases header
      simp only at ht hv hlen' ⊢
      subst ht hv
      congr
      rw [hL, ← hlen', UInt16.ofNat_toNat]
    unfold protect sealRecord
    have hpad : ¬maxPlaintextLength + 1 < p.content.length + 1 + p.length_of_padding := by omega
    have hct : ¬maxCiphertextLength < inner.length + tagLength s.aead := by omega
    simp only [htype, hempty, hmax, hpad, hseq, hinner_eq, hct, hheader, henc, ↓reduceIte,
      Option.map_some]

/-! ## Examples -/

namespace Spec.Tlsrecord

open Spec.Notation
open Spec.Tlsext
open Spec.Tls13 (Suite Aead)

-- Core has no `DecidableEq` for `Except`; the examples compare `Except` results with `decide`.
deriving instance DecidableEq for Except

-- RFC 8448 §3: the client's `close_notify` record, written and read.
example :
    let key : List UInt8 := [0x17, 0x42, 0x2d, 0xda, 0x59, 0x6e, 0xd5, 0xd9, 0xac, 0xd8, 0x90,
      0xe3, 0xc6, 0x3f, 0x50, 0x51]
    let iv : List UInt8 := [0x5b, 0x78, 0x92, 0x3d, 0xee, 0x08, 0x57, 0x90, 0x33, 0xe5, 0x23,
      0xd9]
    let record : List UInt8 := [0x17, 0x03, 0x03, 0x00, 0x13, 0xc9, 0x87, 0x27, 0x60, 0x65,
      0x56, 0x66, 0xb7, 0x4d, 0x7f, 0xf1, 0x15, 0x3e, 0xfd, 0x6d, 0xb6, 0xd0, 0xb0, 0xe3]
    protect Spec.Tls13.aes128GcmSha256 key iv (by decide) 1 ContentType.alert [0x01, 0x00] 0
        = some record
      ∧ unprotect Spec.Tls13.aes128GcmSha256 key iv (by decide) 1 record
        = .ok ⟨[0x01, 0x00], ContentType.alert, 0⟩ := by
  decide +kernel

-- The nonce of sequence number 1 differs from the iv in the last byte.
example : perRecordNonce [0x5b, 0x78, 0x92, 0x3d, 0xee, 0x08, 0x57, 0x90, 0x33, 0xe5, 0x23, 0xd9]
      1 (by decide)
    = [0x5b, 0x78, 0x92, 0x3d, 0xee, 0x08, 0x57, 0x90, 0x33, 0xe5, 0x23, 0xd8] := by
  decide

-- The zero bytes after the type are padding; zero bytes alone have no type.
example : innerSplit [0x01, 0x00, ContentType.alert, 0x00, 0x00]
      = some ⟨[0x01, 0x00], ContentType.alert, 2⟩
    ∧ innerSplit (innerPlaintext [] ContentType.application_data 3)
      = some ⟨[], ContentType.application_data, 3⟩
    ∧ innerSplit [0x00, 0x00, 0x00] = none ∧ innerSplit [] = none := by
  decide

-- Records that `protect` does not write and `unprotect` refuses.
example :
    let key := List.replicate 16 0
    let iv := List.replicate 12 0
    protect Spec.Tls13.aes128GcmSha256 key iv (by decide) 0 ContentType.change_cipher_spec [0x01] 0
        = none
      ∧ protect Spec.Tls13.aes128GcmSha256 key iv (by decide) 0 ContentType.alert [] 0 = none
      ∧ unprotect Spec.Tls13.aes128GcmSha256 key iv (by decide) 0
          [0x16, 0x03, 0x03, 0x00, 0x01, 0x00]
        = .error AlertDescription.unexpected_message
      ∧ unprotect Spec.Tls13.aes128GcmSha256 key iv (by decide) 0
          [0x17, 0x03, 0x03, 0x00, 0x02, 0x00]
        = .error AlertDescription.decode_error
      ∧ unprotect Spec.Tls13.aes128GcmSha256 key iv (by decide) 0
          [0x17, 0x03, 0x01, 0x00, 0x01, 0x00]
        = .error AlertDescription.decode_error
      ∧ unprotect Spec.Tls13.aes128GcmSha256 key iv (by decide) 0
          ([0x17, 0x03, 0x03, 0x00, 0x10] ++ List.replicate 16 0)
        = .error AlertDescription.bad_record_mac
      ∧ unprotect Spec.Tls13.aes128GcmSha256 key iv (by decide) 0xFFFFFFFFFFFFFFFF
          ([0x17, 0x03, 0x03, 0x00, 0x11] ++ List.replicate 17 0)
        = .error AlertDescription.internal_error := by
  decide

-- §5.5 allows 2^24.5 records under one AES-GCM key (up to 23726565), but `protect` writes more:
-- all but the last sequence number.
example :
    let key := List.replicate 16 0
    let iv := List.replicate 12 0
    (protect Spec.Tls13.aes128GcmSha256 key iv (by decide) 23726566 ContentType.application_data
        [0x01] 0).isSome
      ∧ (protect Spec.Tls13.aes128GcmSha256 key iv (by decide) 0xFFFFFFFFFFFFFFFE
        ContentType.application_data [0x01] 0).isSome
      ∧ protect Spec.Tls13.aes128GcmSha256 key iv (by decide) 0xFFFFFFFFFFFFFFFF
        ContentType.application_data [0x01] 0 = none := by
  decide +kernel

end Spec.Tlsrecord
