module

public import tls.Wire
public import tls.KeySchedule
public import AesModesGcm
public import AesModesCcm
public import Chacha
public import Block
import all ModesGcm
import all ModesCcm

/-!
# The TLS 1.3 record layer

Sources: [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846)
- `maxPlaintextLength`: [§5.1](https://www.rfc-editor.org/rfc/rfc9846#section-5.1)
- `maxCiphertextLength`, `Header`, `protectedContentTypes`, `headerAlert`, `sealRecord`,
  `protect`, `unprotect`: [§5.2](https://www.rfc-editor.org/rfc/rfc9846#section-5.2), with the
  rules of [§5](https://www.rfc-editor.org/rfc/rfc9846#section-5) (record types),
  [§5.4](https://www.rfc-editor.org/rfc/rfc9846#section-5.4) (sizes, empty content) and
  [§6.2](https://www.rfc-editor.org/rfc/rfc9846#section-6.2) (`record_overflow`)
- `perRecordNonce`, `lastSequenceNumber`: [§5.3](https://www.rfc-editor.org/rfc/rfc9846#section-5.3)
- `innerPlaintext`, `TLSInnerPlaintext`, `innerSplit`: §5.2 and §5.4
- `tagLength`, `aeadEncrypt`, `aeadDecrypt`: the AEADs of
  [Appendix B.4](https://www.rfc-editor.org/rfc/rfc9846#appendix-B.4):
  [RFC 5116 §5.1–§5.3](https://www.rfc-editor.org/rfc/rfc5116#section-5.1) (AES-GCM,
  AES-128-CCM), [RFC 6655 §6.1](https://www.rfc-editor.org/rfc/rfc6655#section-6.1)
  (AES-128-CCM-8), [RFC 8439 §2.8](https://www.rfc-editor.org/rfc/rfc8439#section-2.8)
  (ChaCha20-Poly1305).
-/

namespace Spec.Tlsrecord

open Spec.Notation
open Spec.Tlsext
open Spec.Tls13 (Suite Aead)

public def maxPlaintextLength : Nat := 2 ^ 14

def maxCiphertextLength : Nat := 2 ^ 14 + 256

/-- The fields of `TLSPlaintext` and `TLSCiphertext` before the fragment. -/
public structure Header where
  type : ContentType
  legacy_record_version : ProtocolVersion
  length : UInt16
  deriving @[expose] DecidableEq, Repr

public instance : Codec Header :=
  Codec.ofFields (fun h => (h.type, h.legacy_record_version, h.length))
    (fun p => ⟨p.1, p.2.1, p.2.2⟩)

/-! ## The AEADs -/

/-- The bytes that `AEAD-Encrypt` adds to the plaintext. -/
def tagLength : Aead → Nat
  | .aes128Ccm8 => 8
  | _ => 16

/-- `AEAD-Encrypt`, giving the ciphertext and then the tag; every nonce is 12 bytes
(`N_MIN = N_MAX = 12`). -/
def aeadEncrypt (aead : Aead) (key nonce additional_data plaintext : List UInt8) :
    Option (List UInt8) :=
  match aead, Codec.decodeExact (α := Vector UInt8 12) nonce with
  | .aes128Gcm, some n => (Codec.decodeExact key).map fun (k : Vector UInt8 16) =>
      Spec.AesModes.aesGcmEncrypt 4 k n.toList (by simp [Spec.Modes.ivLenOk]) additional_data
        plaintext 16
  | .aes256Gcm, some n => (Codec.decodeExact key).map fun (k : Vector UInt8 32) =>
      Spec.AesModes.aesGcmEncrypt 8 k n.toList (by simp [Spec.Modes.ivLenOk]) additional_data
        plaintext 16
  | .chacha20Poly1305, some n => (Codec.decodeExact key).map fun k =>
      let encrypted := Spec.Chacha.chacha20AeadEncrypt k n additional_data plaintext
      encrypted.1 ‖ encrypted.2.toList
  | .aes128Ccm, some n => (Codec.decodeExact key).bind fun (k : Vector UInt8 16) =>
      if h : Spec.Modes.payloadLenFitsQ 3 plaintext.length then
        some (Spec.AesModes.aesCcmEncrypt 4 k n.toList (by simp [Spec.Modes.nonceLenOk])
          additional_data plaintext (by simpa [Spec.Modes.qOfNonceLen] using h) 16)
      else none
  | .aes128Ccm8, some n => (Codec.decodeExact key).bind fun (k : Vector UInt8 16) =>
      if h : Spec.Modes.payloadLenFitsQ 3 plaintext.length then
        some (Spec.AesModes.aesCcmEncrypt 4 k n.toList (by simp [Spec.Modes.nonceLenOk])
          additional_data plaintext (by simpa [Spec.Modes.qOfNonceLen] using h) 8)
      else none
  | _, _ => none

/-- `AEAD-Decrypt` of the ciphertext and the tag. -/
def aeadDecrypt (aead : Aead) (key nonce additional_data ciphertext : List UInt8) :
    Option (List UInt8) :=
  match aead, Codec.decodeExact (α := Vector UInt8 12) nonce with
  | .aes128Gcm, some n => (Codec.decodeExact key).bind fun (k : Vector UInt8 16) =>
      Spec.AesModes.aesGcmDecrypt 4 k n.toList (by simp [Spec.Modes.ivLenOk]) additional_data
        ciphertext 16
  | .aes256Gcm, some n => (Codec.decodeExact key).bind fun (k : Vector UInt8 32) =>
      Spec.AesModes.aesGcmDecrypt 8 k n.toList (by simp [Spec.Modes.ivLenOk]) additional_data
        ciphertext 16
  | .chacha20Poly1305, some n => (Codec.decodeExact key).bind fun k =>
      (Codec.decodeExact (ciphertext.drop (ciphertext.length - 16))).bind
        fun (tag : Vector UInt8 16) => Spec.Chacha.chacha20AeadDecrypt k n additional_data
          (ciphertext.take (ciphertext.length - 16)) tag.toList
  | .aes128Ccm, some n => (Codec.decodeExact key).bind fun (k : Vector UInt8 16) =>
      Spec.AesModes.aesCcmDecrypt 4 k n.toList (by simp [Spec.Modes.nonceLenOk])
        additional_data ciphertext 16
  | .aes128Ccm8, some n => (Codec.decodeExact key).bind fun (k : Vector UInt8 16) =>
      Spec.AesModes.aesCcmDecrypt 4 k n.toList (by simp [Spec.Modes.nonceLenOk])
        additional_data ciphertext 8
  | _, _ => none

/-! ## Records -/

/-- `iv_length` is at least 8, the length of the sequence number. -/
def perRecordNonce (write_iv : List UInt8) (seq : UInt64) (h : 8 ≤ write_iv.length) :
    List UInt8 :=
  Spec.Block.xorBytes
    (List.replicate (write_iv.length - 8) 0
      ‖ Spec.Endian.beFixedBytes 8
          ⟨seq.toNat, Nat.lt_of_lt_of_le seq.toNat_lt_size (by decide)⟩)
    write_iv (by simp [Spec.Endian.length_beFixedBytes]; omega)

/-- The sequence number that a record does not get. -/
-- Unspecified in RFC 9846 §5.3 (the connection ends before a sequence number would wrap);
-- OpenSSL's choice: it ends one record earlier.
def lastSequenceNumber : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The encoding of a `TLSInnerPlaintext`. -/
def innerPlaintext (content : List UInt8) (type : ContentType) (length_of_padding : Nat) :
    List UInt8 :=
  content ‖ [type] ‖ List.replicate length_of_padding 0

public structure TLSInnerPlaintext where
  content : List UInt8
  type : ContentType
  length_of_padding : Nat
  deriving @[expose] DecidableEq, Repr

/-- The type is the last byte that is not zero. -/
def innerSplit (inner : List UInt8) : Option TLSInnerPlaintext :=
  match inner.reverse.dropWhile (· == 0) with
  | [] => none
  | type :: contentReversed =>
    some ⟨contentReversed.reverse, type, inner.length - contentReversed.length - 1⟩

/-- A protected `change_cipher_spec` is an error, and the other types are not defined. -/
def protectedContentTypes : List ContentType :=
  [ContentType.alert, ContentType.handshake, ContentType.application_data]

/-- The checks of a `TLSCiphertext` header, which come before its `encrypted_record`, for a
receiver that takes the outer types `types`. -/
public def headerAlert (types : List ContentType) (header : Header) : Option AlertDescription :=
  if header.type ∉ types then some AlertDescription.unexpected_message
  -- Unspecified in RFC 9846 Appendix E, which permits checking the encrypted record version;
  -- OpenSSL's choice: it checks it.
  else if header.legacy_record_version ≠ ProtocolVersion.tls1_2 then
    some AlertDescription.decode_error
  else if maxCiphertextLength < header.length.toNat then some AlertDescription.record_overflow
  else none

/-- The `TLSCiphertext` of an encoded inner plaintext. -/
def sealRecord (s : Suite) (key iv : List UInt8) (hiv : 8 ≤ iv.length) (seq : UInt64)
    (inner : List UInt8) : Option (List UInt8) :=
  let length := inner.length + tagLength s.aead
  if maxCiphertextLength < length then none
  else
    let header : Header :=
      ⟨ContentType.application_data, ProtocolVersion.tls1_2, UInt16.ofNat length⟩
    (aeadEncrypt s.aead key (perRecordNonce iv seq hiv) (encode header) inner).map
      (encode header ‖ ·)

/-- `none` for what a sender must not send, and for keys the AEAD does not take. -/
public def protect (s : Suite) (key iv : List UInt8) (hiv : 8 ≤ iv.length) (seq : UInt64)
    (type : ContentType) (content : List UInt8) (length_of_padding : Nat) :
    Option (List UInt8) :=
  if type ∉ protectedContentTypes then none
  else if content = [] ∧ type ≠ ContentType.application_data then none
  else if maxPlaintextLength < content.length then none
  else if maxPlaintextLength + 1 < content.length + 1 + length_of_padding then none
  else if seq = lastSequenceNumber then none
  -- OpenSSL deviates from RFC 9846 §5.5: the sender checks sequence exhaustion but does not
  -- update keys or stop at the earlier AES-GCM usage bound.
  else sealRecord s key iv hiv seq (innerPlaintext content type length_of_padding)

/-- One received record. -/
public def unprotect (s : Suite) (key iv : List UInt8) (hiv : 8 ≤ iv.length) (seq : UInt64)
    (record : List UInt8) : Except AlertDescription TLSInnerPlaintext :=
  match decode (α := Header) record with
  | none => .error AlertDescription.decode_error
  | some (header, encrypted_record) =>
    if header.length.toNat ≠ encrypted_record.length then .error AlertDescription.decode_error
    else match headerAlert [ContentType.application_data] header with
    | some alert => .error alert
    | none =>
      -- Unspecified in RFC 9846 §5.2 (too short for the type); OpenSSL's choice.
      if encrypted_record.length < tagLength s.aead + 1 then .error AlertDescription.bad_record_mac
      else if seq = lastSequenceNumber then .error AlertDescription.internal_error
      else match aeadDecrypt s.aead key (perRecordNonce iv seq hiv) (encode header)
          encrypted_record with
      | none => .error AlertDescription.bad_record_mac
      | some inner =>
        match innerSplit inner with
        | none => .error AlertDescription.unexpected_message
        | some p =>
          -- OpenSSL deviates from RFC 9846 §5.4: it checks the size after stripping padding.
          -- The bound on TLSInnerPlaintext includes the content type and padding.
          if maxPlaintextLength < p.content.length then .error AlertDescription.record_overflow
          else if p.type ∉ protectedContentTypes then .error AlertDescription.unexpected_message
          else if p.content = [] ∧ p.type ≠ ContentType.application_data then
            .error AlertDescription.unexpected_message
          else .ok p

end Spec.Tlsrecord
