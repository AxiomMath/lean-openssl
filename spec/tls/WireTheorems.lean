module

public import tls.Wire
public import tls.Wire.PresentationTheorems
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all Endian

/-!
# TLS handshake messages: theorems and examples for `Wire.lean`

Sources:
- Examples: [RFC 8448 §3](https://www.rfc-editor.org/rfc/rfc8448#section-3)
-/

namespace Spec.Tlsext

open Spec.Notation
open Presentation
open LawfulCodec

/-! ## Theorems -/

public instance : LawfulCodec Handshake :=
  LawfulCodec.ofFields (β := Handshake) (fun h => (h.msg_type, h.body)) (fun p => ⟨p.1, p.2⟩) (fun _ => rfl)
    (fun _ => rfl)

instance : LawfulCodec Extension :=
  LawfulCodec.ofFields (β := Extension) (fun e => (e.extension_type, e.extension_data)) (fun p => ⟨p.1, p.2⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- `ClientHello.decode` reads exactly the encodings. -/
public theorem ClientHello.decode_eq_some_iff (bs : List UInt8) (ch : ClientHello) :
    ClientHello.decode bs = some ch ↔ ch.encode = bs := by
  constructor
  · intro h
    unfold ClientHello.decode at h
    split at h
    · rename_i version random sessionId cipherSuites compressionMethods rest hf
      have hb := (LawfulCodec.decode_eq_some_iff bs _ rest).1 hf
      split at h
      · rename_i hr
        cases h; subst hr
        simpa [ClientHello.encode, ClientHello.fixedPart] using hb
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨block, hblock, rfl⟩ := h
        have he := (LawfulCodec.decodeExact_eq_some_iff rest block).1 hblock
        rw [← hb, ← he]; rfl
    · cases h
  · intro h
    subst h
    unfold ClientHello.decode
    have hf := (LawfulCodec.decode_eq_some_iff (α := ClientHello.FixedPart) (Codec.encode ch.fixedPart
      ‖ (ch.extensions.map Codec.encode).getD []) ch.fixedPart
        ((ch.extensions.map Codec.encode).getD [])).2 rfl
    rw [ClientHello.encode, hf]
    cases hx : ch.extensions with
    | none =>
      simp only [Option.map_none, Option.getD_none, ↓reduceIte, Option.some.injEq]
      cases ch; cases hx; rfl
    | some block =>
      have hd := (LawfulCodec.decodeExact_eq_some_iff (Codec.encode block) block).2 rfl
      simp only [Option.map_some, Option.getD_some, LawfulCodec.encode_ne_nil block, ↓reduceIte, hd,
        Option.some.injEq]
      cases ch; cases hx; rfl

/-- `clientHelloMessage` reads exactly the `client_hello` messages that hold an encoding. -/
public theorem clientHelloMessage_eq_some_iff (bs : List UInt8) (ch : ClientHello) :
    clientHelloMessage bs = some ch ↔
      ∃ h : Handshake, h.msg_type = HandshakeType.client_hello ∧ h.body.items = ch.encode
        ∧ Codec.encode h = bs := by
  constructor
  · intro hm
    unfold clientHelloMessage at hm
    split at hm
    · rename_i hs hd
      split at hm
      · rename_i ht
        exact ⟨hs, ht, ((ClientHello.decode_eq_some_iff _ _).1 hm).symm,
          (LawfulCodec.decodeExact_eq_some_iff bs hs).1 hd⟩
      · cases hm
    · cases hm
  · rintro ⟨hs, ht, hb, rfl⟩
    unfold clientHelloMessage
    rw [(LawfulCodec.decodeExact_eq_some_iff _ hs).2 rfl]
    simp only [ht, ↓reduceIte, hb]
    exact (ClientHello.decode_eq_some_iff _ _).2 rfl

/-! ## Examples -/

-- RFC 8448 §3's ClientHello and its extension types.
example :
    let message : List UInt8 := [0x01, 0x00, 0x00, 0xc0, 0x03, 0x03, 0xcb, 0x34, 0xec, 0xb1,
      0xe7, 0x81, 0x63, 0xba, 0x1c, 0x38, 0xc6, 0xda, 0xcb, 0x19, 0x6a, 0x6d, 0xff, 0xa2, 0x1a,
      0x8d, 0x99, 0x12, 0xec, 0x18, 0xa2, 0xef, 0x62, 0x83, 0x02, 0x4d, 0xec, 0xe7, 0x00, 0x00,
      0x06, 0x13, 0x01, 0x13, 0x03, 0x13, 0x02, 0x01, 0x00, 0x00, 0x91, 0x00, 0x00, 0x00, 0x0b,
      0x00, 0x09, 0x00, 0x00, 0x06, 0x73, 0x65, 0x72, 0x76, 0x65, 0x72, 0xff, 0x01, 0x00, 0x01,
      0x00, 0x00, 0x0a, 0x00, 0x14, 0x00, 0x12, 0x00, 0x1d, 0x00, 0x17, 0x00, 0x18, 0x00, 0x19,
      0x01, 0x00, 0x01, 0x01, 0x01, 0x02, 0x01, 0x03, 0x01, 0x04, 0x00, 0x23, 0x00, 0x00, 0x00,
      0x33, 0x00, 0x26, 0x00, 0x24, 0x00, 0x1d, 0x00, 0x20, 0x99, 0x38, 0x1d, 0xe5, 0x60, 0xe4,
      0xbd, 0x43, 0xd2, 0x3d, 0x8e, 0x43, 0x5a, 0x7d, 0xba, 0xfe, 0xb3, 0xc0, 0x6e, 0x51, 0xc1,
      0x3c, 0xae, 0x4d, 0x54, 0x13, 0x69, 0x1e, 0x52, 0x9a, 0xaf, 0x2c, 0x00, 0x2b, 0x00, 0x03,
      0x02, 0x03, 0x04, 0x00, 0x0d, 0x00, 0x20, 0x00, 0x1e, 0x04, 0x03, 0x05, 0x03, 0x06, 0x03,
      0x02, 0x03, 0x08, 0x04, 0x08, 0x05, 0x08, 0x06, 0x04, 0x01, 0x05, 0x01, 0x06, 0x01, 0x02,
      0x01, 0x04, 0x02, 0x05, 0x02, 0x06, 0x02, 0x02, 0x02, 0x00, 0x2d, 0x00, 0x02, 0x01, 0x01,
      0x00, 0x1c, 0x00, 0x02, 0x40, 0x01]
    (clientHelloMessage message).map (fun ch => ch.extensionList.map (·.extension_type))
      = some [0, 0xff01, 10, 0x23, 51, 43, 13, 45, 28] := by
  decide +kernel

-- RFC 8448 §3's ServerHello: TLS_AES_128_GCM_SHA256, with `key_share` and `supported_versions`.
example :
    let message : List UInt8 := [0x02, 0x00, 0x00, 0x56, 0x03, 0x03, 0xa6, 0xaf, 0x06, 0xa4,
      0x12, 0x18, 0x60, 0xdc, 0x5e, 0x6e, 0x60, 0x24, 0x9c, 0xd3, 0x4c, 0x95, 0x93, 0x0c, 0x8a,
      0xc5, 0xcb, 0x14, 0x34, 0xda, 0xc1, 0x55, 0x77, 0x2e, 0xd3, 0xe2, 0x69, 0x28, 0x00, 0x13,
      0x01, 0x00, 0x00, 0x2e, 0x00, 0x33, 0x00, 0x24, 0x00, 0x1d, 0x00, 0x20, 0xc9, 0x82, 0x88,
      0x76, 0x11, 0x20, 0x95, 0xfe, 0x66, 0x76, 0x2b, 0xdb, 0xf7, 0xc6, 0x72, 0xe1, 0x56, 0xd6,
      0xcc, 0x25, 0x3b, 0x83, 0x3d, 0xf1, 0xdd, 0x69, 0xb1, 0xb0, 0x4e, 0x75, 0x1f, 0x0f, 0x00,
      0x2b, 0x00, 0x02, 0x03, 0x04]
    ((Codec.decodeExact (α := Handshake) message).bind fun h =>
        if h.msg_type = HandshakeType.server_hello then
          Codec.decodeExact (α := ServerHello) h.body.items
        else none).map
      (fun sh => (sh.legacy_version, sh.cipher_suite, sh.extensions.items.map (·.extension_type)))
      = some (ProtocolVersion.tls1_2, #v[0x13, 0x01], [51, 43]) := by
  decide +kernel

-- RFC 8448 §3: the `supported_groups` of the ClientHello, nine groups: x25519, secp256r1,
-- secp384r1, secp521r1 and ffdhe2048 to ffdhe8192.
example :
    (Codec.decodeExact (α := NamedGroupList) [0x00, 0x12, 0x00, 0x1d, 0x00, 0x17, 0x00, 0x18,
      0x00, 0x19, 0x01, 0x00, 0x01, 0x01, 0x01, 0x02, 0x01, 0x03, 0x01, 0x04]).map
      (·.named_group_list.items)
      = some [NamedGroup.x25519, 0x0017, 0x0018, 0x0019, 0x0100, 0x0101, 0x0102, 0x0103,
        0x0104] := by
  decide +kernel

-- RFC 8448 §3: the `signature_algorithms` of the ClientHello, fifteen schemes.
example :
    (Codec.decodeExact (α := SignatureSchemeList) [0x00, 0x1e, 0x04, 0x03, 0x05, 0x03, 0x06,
      0x03, 0x02, 0x03, 0x08, 0x04, 0x08, 0x05, 0x08, 0x06, 0x04, 0x01, 0x05, 0x01, 0x06, 0x01,
      0x02, 0x01, 0x04, 0x02, 0x05, 0x02, 0x06, 0x02, 0x02, 0x02]).map
      (·.supported_signature_algorithms.items)
      = some [SignatureScheme.ecdsa_secp256r1_sha256, SignatureScheme.ecdsa_secp384r1_sha384,
        SignatureScheme.ecdsa_secp521r1_sha512, SignatureScheme.ecdsa_sha1,
        SignatureScheme.rsa_pss_rsae_sha256, SignatureScheme.rsa_pss_rsae_sha384,
        SignatureScheme.rsa_pss_rsae_sha512, SignatureScheme.rsa_pkcs1_sha256,
        SignatureScheme.rsa_pkcs1_sha384, SignatureScheme.rsa_pkcs1_sha512,
        SignatureScheme.rsa_pkcs1_sha1, 0x0402, 0x0502, 0x0602, 0x0202] := by
  decide +kernel

-- RFC 8448 §3: the `key_share` of the ClientHello, one X25519 share of 32 bytes.
example :
    (Codec.decodeExact (α := KeyShareClientHello) [0x00, 0x24, 0x00, 0x1d, 0x00, 0x20, 0x99,
      0x38, 0x1d, 0xe5, 0x60, 0xe4, 0xbd, 0x43, 0xd2, 0x3d, 0x8e, 0x43, 0x5a, 0x7d, 0xba, 0xfe,
      0xb3, 0xc0, 0x6e, 0x51, 0xc1, 0x3c, 0xae, 0x4d, 0x54, 0x13, 0x69, 0x1e, 0x52, 0x9a, 0xaf,
      0x2c]).map (·.client_shares.items.map fun e => (e.group, e.key_exchange.items.length))
      = some [(NamedGroup.x25519, 32)] := by
  decide +kernel

-- RFC 8448 §3: the `server_name` of the ClientHello, the `host_name` `server`.
example :
    (Codec.decodeExact (α := ServerNameList) [0x00, 0x09, 0x00, 0x00, 0x06, 0x73, 0x65, 0x72,
      0x76, 0x65, 0x72]).map (·.server_name_list.items.map fun s => (s.name_type, s.name.items))
      = some [(NameType.host_name, [0x73, 0x65, 0x72, 0x76, 0x65, 0x72])] := by
  decide +kernel

-- RFC 8448 §3: the ClientHello record begins with `16`, the protected records with `17`.
example : encode ContentType.handshake = [0x16]
    ∧ encode ContentType.application_data = [0x17] := by
  decide

-- Table 1 for `server_name`, `oid_filters` and `key_share`.
example : SpecifiedFor ExtensionType.server_name .certificate_request
    ∧ ¬ SpecifiedFor ExtensionType.server_name .server_hello
    ∧ ¬ SpecifiedFor ExtensionType.oid_filters .client_hello
    ∧ SpecifiedFor ExtensionType.key_share .hello_retry_request := by
  decide

-- An `Extension`: two bytes of type, two of length, the data.
example : encode (⟨ExtensionType.supported_versions, opaqueOf [3, 3, 4] (by decide)⟩ : Extension)
      = [0x00, 0x2b, 0x00, 0x03, 3, 3, 4]
    ∧ decode (α := Extension) [0x00, 0x2b, 0x00, 0x02, 0x07] = none := by
  decide +kernel

-- The data of the first `key_share` of a block; no `cookie`.
example :
    let block := [⟨ExtensionType.key_share, opaqueOf [0, 0x1d] (by decide)⟩,
      ⟨ExtensionType.key_share, opaqueOf [0, 0x17] (by decide)⟩]
    extensionData block ExtensionType.key_share = some [0, 0x1d]
      ∧ extensionData block ExtensionType.cookie = none
      ∧ (extension ExtensionType.cookie [7]).map encode = some [0x00, 0x2c, 0x00, 0x01, 7] := by
  decide +kernel

-- Blocks that are and are not allowed; an unrecognized type (0x0A0A) is allowed anywhere.
example :
    let table := extensionMessages.map Prod.fst
    let emptyExtension (t : ExtensionType) : Extension := ⟨t, opaqueOf [] (by decide)⟩
    ¬ ExtensionsValid table .client_hello
        [emptyExtension ExtensionType.server_name, emptyExtension ExtensionType.server_name]
    ∧ ¬ ExtensionsValid table .client_hello
        [emptyExtension ExtensionType.pre_shared_key, emptyExtension ExtensionType.key_share]
    ∧ ExtensionsValid table .server_hello
        [emptyExtension ExtensionType.pre_shared_key, emptyExtension ExtensionType.key_share]
    ∧ ¬ ExtensionsValid table .client_hello [emptyExtension ExtensionType.oid_filters]
    ∧ ExtensionsValid [] .client_hello [emptyExtension ExtensionType.oid_filters]
    ∧ ExtensionsValid table .server_hello [emptyExtension 0x0A0A] := by
  decide +kernel

-- TLS 1.3, then TLS 1.2: one byte of length and four of versions.
example : (Codec.decodeExact (α := SupportedVersions) [4, 0x03, 0x04, 0x03, 0x03]).map
      (·.versions.items) = some [ProtocolVersion.tls1_3, ProtocolVersion.tls1_2] := by
  decide +kernel

-- No extensions block, an empty one, and bytes that are not a block.
example :
    let hello : List UInt8 := [0x03, 0x03] ++ List.replicate 32 0 ++ [0, 0, 2, 0x13, 0x01, 1, 0]
    (ClientHello.decode hello).map (·.extensions.isNone) = some true
    ∧ (ClientHello.decode (hello ++ [0, 0])).map (·.extensionList) = some []
    ∧ ClientHello.decode (hello ++ [0]) = none
    ∧ ClientHello.decode (hello ++ [0, 0, 0]) = none
    ∧ (clientHelloMessage ([1, 0, 0, 41] ++ hello)).isSome
    ∧ clientHelloMessage ([2, 0, 0, 41] ++ hello) = none := by
  decide +kernel

-- `SelectableCipherSuite`: the server's own order is not part of the rule.
example :
    let supported : List CipherSuite := [#v[0x13, 0x02], #v[0x13, 0x01]]
    let offered : List CipherSuite := [#v[0x13, 0x01], #v[0x13, 0x03]]
    SelectableCipherSuite supported offered #v[0x13, 0x01]
      ∧ ¬ SelectableCipherSuite supported offered #v[0x13, 0x02]
      ∧ ¬ SelectableCipherSuite supported offered #v[0x13, 0x03] := by
  decide

-- `rsa_pkcs1_sha256` and `ecdsa_sha1` are not defined for a CertificateVerify.
example :
    schemeIsLegalInCertificateVerify SignatureScheme.rsa_pss_rsae_sha256 = true
      ∧ schemeIsLegalInCertificateVerify SignatureScheme.rsa_pkcs1_sha256 = false
      ∧ schemeIsLegalInCertificateVerify SignatureScheme.ecdsa_sha1 = false
      ∧ schemeIsLegalInCertificateVerify SignatureScheme.ed25519 = true := by
  decide

-- An empty list asks for a HelloRetryRequest.
example : (Codec.decodeExact (α := KeyShareClientHello) [0, 0]).map (·.client_shares.items)
      = some [] := by
  decide +kernel

-- A server may answer the client's x25519 share or ask for secp256r1 (0x0017), but not ask for
-- x25519.
example :
    let share : KeyShareEntry := ⟨NamedGroup.x25519, opaqueOf [1] (by decide)⟩
    let groups : List NamedGroup := [NamedGroup.x25519, 0x0017]
    SelectableClientShare groups groups [share] share
      ∧ SelectableRetryGroup groups groups [share] 0x0017
      ∧ ¬ SelectableRetryGroup groups groups [share] NamedGroup.x25519
      ∧ ¬ SelectableClientShare [0x0017] groups [share] share := by
  decide

-- A `ProtocolNameList`: `h2`, then `http/1.1`.
example : (Codec.decodeExact (α := ProtocolNameList)
      [0, 12, 2, 0x68, 0x32, 8, 0x68, 0x74, 0x74, 0x70, 0x2f, 0x31, 0x2e, 0x31]).map
        (·.protocol_name_list.items.map (·.items))
    = some [[0x68, 0x32], [0x68, 0x74, 0x74, 0x70, 0x2f, 0x31, 0x2e, 0x31]] := by
  decide +kernel

end Spec.Tlsext
