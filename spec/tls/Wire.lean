module

public import tls.Wire.Presentation
import all tls.Wire.Presentation

/-!
# TLS handshake messages, extensions, content types and alerts

Sources: [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846)
- `HandshakeType.*`, `Handshake`, `handshake?`:
  [§4](https://www.rfc-editor.org/rfc/rfc9846#section-4) (also
  [B.3](https://www.rfc-editor.org/rfc/rfc9846#appendix-B.3))
- `ExtensionType.*`, `Extension`, `extensionData`, `extension`,
  `ExtensionMessage`, `extensionMessages`, `SpecifiedFor`, `NoDuplicateTypes`,
  `PreSharedKeyLast`, `ExtensionsValid`: Table 1 of [§4.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.3).
  Legacy extension code points follow the
  [IANA registry](https://www.iana.org/assignments/tls-extensiontype-values/tls-extensiontype-values.xhtml).
  That an unrecognized type is allowed in a ClientHello is
  [§4.2.2](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.2), `extensions`.
- `ProtocolVersion`, `ProtocolVersion.tls1_2`: §4.2.2
- `ProtocolVersion.tls1_3`, `SupportedVersions`: the ClientHello's case of the `select` in
  [§4.3.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.1)
- `Random`, `CipherSuite`, `ClientHello`, `ClientHello.encode`, `ClientHello.decode`,
  `clientHelloMessage`: §4.2.2
- `CipherSuite.*`: [Appendix B.4](https://www.rfc-editor.org/rfc/rfc9846#appendix-B.4)
- `SelectableCipherSuite`, `ServerHello`: [§4.2.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.3)
- `SignatureScheme.*`, `SignatureSchemeList`, `schemeIsLegalInCertificateVerify`:
  [§4.3.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.3)
- `ecdsa_brainpoolP256r1tls13_sha256` … `ecdsa_brainpoolP512r1tls13_sha512`:
  [RFC 8734 §4](https://www.rfc-editor.org/rfc/rfc8734#section-4)
- `sm2sig_sm3`:
  [RFC 8998 §2](https://www.rfc-editor.org/rfc/rfc8998#section-2)
- `mldsa44`, `mldsa65`, `mldsa87`: IANA's [TLS SignatureScheme registry](https://www.iana.org/assignments/tls-parameters),
  where draft-ietf-tls-mldsa-06 assigns them
- `slhdsa_sha2_128s` … `slhdsa_shake_256f`: the [TLS SignatureScheme registry](https://www.iana.org/assignments/tls-parameters),
  where draft-reddy-tls-slhdsa-01 assigns them
- `NamedGroup.*`, `NamedGroupList`, `SelectableGroup`:
  [§4.3.7](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.7)
- `NamedGroup.X25519MLKEM768`: [RFC 10024 §7](https://www.rfc-editor.org/rfc/rfc10024#section-7)
- `KeyShareEntry`, `KeyShareClientHello`, `SelectableClientShare`, `SelectableRetryGroup`:
  [§4.3.8](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.8)
- `NameType`, `ServerName`, `ServerNameList`:
  [RFC 6066 §3](https://www.rfc-editor.org/rfc/rfc6066#section-3)
- `ProtocolNameList`: `ProtocolName` and its list in [RFC 7301 §3.1](https://www.rfc-editor.org/rfc/rfc7301#section-3.1)
- `SelectableProtocol`: [RFC 7301 §3.2](https://www.rfc-editor.org/rfc/rfc7301#section-3.2)
- `ContentType.*`: [§5.1](https://www.rfc-editor.org/rfc/rfc9846#section-5.1)
- `AlertDescription.*`: [§6](https://www.rfc-editor.org/rfc/rfc9846#section-6)

`Handshake.body` is the `length` and the selected body together: an `opaque<0..2^24-1>` has the
same bytes. `ServerName` reads the `name` of every `NameType` as a vector with a 16-bit length, as
RFC 6066 asks of the data of every future `NameType`.
-/

namespace Spec.Tlsext

open Spec.Notation
open Presentation

/-! ## Handshake messages -/

/-- `enum { … (255) } HandshakeType`: one byte. -/
public abbrev HandshakeType := UInt8

namespace HandshakeType

public def client_hello : HandshakeType := 1
public def server_hello : HandshakeType := 2
def new_session_ticket : HandshakeType := 4
public def encrypted_extensions : HandshakeType := 8
public def certificate : HandshakeType := 11
public def certificate_request : HandshakeType := 13
public def certificate_verify : HandshakeType := 15
public def finished : HandshakeType := 20
def key_update : HandshakeType := 24
public def message_hash : HandshakeType := 254

end HandshakeType

public structure Handshake where
  msg_type : HandshakeType
  body : opaque<0..2^24-1>
  deriving @[expose] DecidableEq

public instance : Codec Handshake :=
  Codec.ofFields (fun h => (h.msg_type, h.body)) (fun p => ⟨p.1, p.2⟩)

/-- The handshake message of type `t` with the body `body`, or `none` for a body that is too
long. -/
public def handshake? (t : HandshakeType) (body : List UInt8) : Option (List UInt8) :=
  (vectorOf? body).map fun body => Codec.encode (⟨t, body⟩ : Handshake)

/-! ## Extensions -/

/-- `enum { … (65535) } ExtensionType`: two bytes. -/
public abbrev ExtensionType := UInt16

namespace ExtensionType

public def server_name : ExtensionType := 0
def status_request : ExtensionType := 5
public def supported_groups : ExtensionType := 10
public def signature_algorithms : ExtensionType := 13
def use_srtp : ExtensionType := 14
def heartbeat : ExtensionType := 15
public def application_layer_protocol_negotiation : ExtensionType := 16
def client_certificate_type : ExtensionType := 19
def server_certificate_type : ExtensionType := 20
def padding : ExtensionType := 21
def compress_certificate : ExtensionType := 27
def record_size_limit : ExtensionType := 28
def delegated_credential : ExtensionType := 34
def supported_ekt_ciphers : ExtensionType := 39
public def pre_shared_key : ExtensionType := 41
public def early_data : ExtensionType := 42
public def supported_versions : ExtensionType := 43
public def cookie : ExtensionType := 44
public def psk_key_exchange_modes : ExtensionType := 45
def certificate_authorities : ExtensionType := 47
def oid_filters : ExtensionType := 48
def post_handshake_auth : ExtensionType := 49
def signature_algorithms_cert : ExtensionType := 50
public def key_share : ExtensionType := 51
def transparency_info : ExtensionType := 52
def external_id_hash : ExtensionType := 55
def external_session_id : ExtensionType := 56
def quic_transport_parameters : ExtensionType := 57
def ticket_request : ExtensionType := 58
def ech_outer_extensions : ExtensionType := 64768
def encrypted_client_hello : ExtensionType := 65037

-- Earlier TLS extensions used by the client (IANA TLS ExtensionType Values).
def max_fragment_length : ExtensionType := 1
def ec_point_formats : ExtensionType := 11
def srp : ExtensionType := 12
def signed_certificate_timestamp : ExtensionType := 18
def encrypt_then_mac : ExtensionType := 22
-- Registered as extended_main_secret under RFC 9846 §11.1.
def extended_master_secret : ExtensionType := 23
def session_ticket : ExtensionType := 35
def next_protocol_negotiation : ExtensionType := 13172
def renegotiation_info : ExtensionType := 0xff01

-- The CryptoPro compatibility extension recognized by OpenSSL.
def cryptopro : ExtensionType := 0xfde8

end ExtensionType

public structure Extension where
  extension_type : ExtensionType
  extension_data : opaque<0..2^16-1>
  deriving @[expose] DecidableEq

public instance : Codec Extension :=
  Codec.ofFields (fun e => (e.extension_type, e.extension_data)) (fun p => ⟨p.1, p.2⟩)

/-- The data of the first extension of type `t`. -/
public def extensionData (extensions : List Extension) (t : ExtensionType) : Option (List UInt8) :=
  (extensions.find? (·.extension_type == t)).map (·.extension_data.items)

/-- The extension of type `t` with the data `data`, or `none` for data that is too long. -/
public def extension (t : ExtensionType) (data : List UInt8) : Option Extension :=
  (vectorOf? data).map (⟨t, ·⟩)

/-- The messages of Table 1: CH, SH, EE, CT, CR, NST and HRR. -/
public inductive ExtensionMessage where
  | client_hello
  | server_hello
  | encrypted_extensions
  | certificate
  | certificate_request
  | new_session_ticket
  | hello_retry_request
  deriving @[expose] DecidableEq, Repr

open ExtensionType ExtensionMessage in
/-- Table 1: the messages where an extension may appear. -/
public def extensionMessages : List (ExtensionType × List ExtensionMessage) :=
  [ (server_name, [client_hello, encrypted_extensions, certificate_request])
  , (status_request, [client_hello, certificate_request, certificate])
  , (supported_groups, [client_hello, encrypted_extensions])
  , (signature_algorithms, [client_hello, certificate_request])
  , (use_srtp, [client_hello, encrypted_extensions])
  , (heartbeat, [client_hello, encrypted_extensions])
  , (application_layer_protocol_negotiation, [client_hello, encrypted_extensions])
  , (client_certificate_type, [client_hello, encrypted_extensions])
  , (server_certificate_type, [client_hello, encrypted_extensions])
  , (padding, [client_hello])
  , (compress_certificate, [client_hello, certificate_request])
  , (record_size_limit, [client_hello, encrypted_extensions])
  , (delegated_credential, [client_hello, certificate_request, certificate])
  , (supported_ekt_ciphers, [client_hello, encrypted_extensions])
  , (pre_shared_key, [client_hello, server_hello])
  , (early_data, [client_hello, encrypted_extensions, new_session_ticket])
  , (supported_versions, [client_hello, server_hello, hello_retry_request])
  , (cookie, [client_hello, hello_retry_request])
  , (psk_key_exchange_modes, [client_hello])
  , (certificate_authorities, [client_hello, certificate_request])
  , (oid_filters, [certificate_request])
  , (post_handshake_auth, [client_hello])
  , (signature_algorithms_cert, [client_hello, certificate_request])
  , (key_share, [client_hello, server_hello, hello_retry_request])
  , (transparency_info, [client_hello, certificate_request, certificate])
  , (external_id_hash, [client_hello, encrypted_extensions])
  , (external_session_id, [client_hello, encrypted_extensions])
  , (quic_transport_parameters, [client_hello, encrypted_extensions])
  , (ticket_request, [client_hello, encrypted_extensions])
  , (ech_outer_extensions, [client_hello])
  , (encrypted_client_hello, [client_hello, hello_retry_request, encrypted_extensions]) ]

public abbrev SpecifiedFor (t : ExtensionType) (m : ExtensionMessage) : Prop :=
  ∃ row ∈ extensionMessages, row.1 = t ∧ m ∈ row.2

public abbrev NoDuplicateTypes (exts : List Extension) : Prop :=
  (exts.map (·.extension_type)).Nodup

/-- No extension but the last is a `pre_shared_key`. -/
public abbrev PreSharedKeyLast (exts : List Extension) : Prop :=
  ∀ e ∈ exts.dropLast, e.extension_type ≠ ExtensionType.pre_shared_key

/-- An extension block allowed in `m`; it does not check that a response was requested, as that
needs the request. -/
@[expose] public def ExtensionsValid (recognized : List ExtensionType) (m : ExtensionMessage)
    (exts : List Extension) : Prop :=
  NoDuplicateTypes exts
    ∧ (m = .client_hello → PreSharedKeyLast exts)
    ∧ ∀ e ∈ exts, e.extension_type ∈ recognized → SpecifiedFor e.extension_type m

public instance (recognized : List ExtensionType) (m : ExtensionMessage) (exts : List Extension) :
    Decidable (ExtensionsValid recognized m exts) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## supported_versions -/

public abbrev ProtocolVersion := UInt16

public def ProtocolVersion.tls1_2 : ProtocolVersion := 0x0303
public def ProtocolVersion.tls1_3 : ProtocolVersion := 0x0304

/-- The versions, most preferred first. -/
public structure SupportedVersions where
  versions : ProtocolVersion<2..254>
  deriving @[expose] DecidableEq

public instance : Codec SupportedVersions :=
  Codec.ofFields (·.versions) (⟨·⟩)

/-! ## ClientHello and ServerHello -/

public abbrev Random := Vector UInt8 32

public abbrev CipherSuite := Vector UInt8 2

namespace CipherSuite

@[expose, match_pattern] public def TLS_AES_128_GCM_SHA256 : CipherSuite := #v[0x13, 0x01]
@[expose, match_pattern] public def TLS_AES_256_GCM_SHA384 : CipherSuite := #v[0x13, 0x02]
@[expose, match_pattern] public def TLS_CHACHA20_POLY1305_SHA256 : CipherSuite := #v[0x13, 0x03]
@[expose, match_pattern] public def TLS_AES_128_CCM_SHA256 : CipherSuite := #v[0x13, 0x04]
@[expose, match_pattern] public def TLS_AES_128_CCM_8_SHA256 : CipherSuite := #v[0x13, 0x05]

end CipherSuite

public structure ClientHello where
  legacy_version : ProtocolVersion
  random : Random
  legacy_session_id : opaque<0..32>
  cipher_suites : CipherSuite<2..2^16-2>
  legacy_compression_methods : opaque<1..2^8-1>
  /-- `none` when no bytes follow, as §4.2.2 allows for earlier versions of TLS. A present block
  may also have fewer than the 7 octets of §4.2.2, as in TLS 1.2 (RFC 5246 §7.4.1.2), so
  earlier-version ClientHellos decode. -/
  extensions : Option (Extension<0..2^16-1>)
  deriving @[expose] DecidableEq

namespace ClientHello

/-- The fields before `extensions`. -/
public abbrev FixedPart :=
  ProtocolVersion × Random × opaque<0..32> × CipherSuite<2..2^16-2> × opaque<1..2^8-1>

def fixedPart (ch : ClientHello) : FixedPart :=
  (ch.legacy_version, ch.random, ch.legacy_session_id, ch.cipher_suites,
    ch.legacy_compression_methods)

public def encode (ch : ClientHello) : List UInt8 :=
  Codec.encode ch.fixedPart ‖ (ch.extensions.map Codec.encode).getD []

/-- The fields before `extensions`, then, if bytes are left, an extensions block that takes all
of them. -/
public def decode (bs : List UInt8) : Option ClientHello :=
  match Codec.decode (α := FixedPart) bs with
  | some ((version, random, sessionId, cipherSuites, compressionMethods), rest) =>
    if rest = [] then some ⟨version, random, sessionId, cipherSuites, compressionMethods, none⟩
    else (Codec.decodeExact rest).map
      fun block => ⟨version, random, sessionId, cipherSuites, compressionMethods, some block⟩
  | none => none

public def extensionList (ch : ClientHello) : List Extension :=
  (ch.extensions.map (·.items)).getD []

end ClientHello

/-- The ClientHello of a handshake message. -/
public def clientHelloMessage (bs : List UInt8) : Option ClientHello :=
  match Codec.decodeExact (α := Handshake) bs with
  | some h =>
    if h.msg_type = HandshakeType.client_hello then ClientHello.decode h.body.items else none
  | none => none

/-- A cipher suite of the ClientHello's `cipher_suites` that the server supports. -/
public abbrev SelectableCipherSuite (supported offered : List CipherSuite) (c : CipherSuite) : Prop :=
  c ∈ offered ∧ c ∈ supported

/-- A ServerHello, also the one of a HelloRetryRequest. -/
public structure ServerHello where
  legacy_version : ProtocolVersion
  random : Random
  legacy_session_id_echo : opaque<0..32>
  cipher_suite : CipherSuite
  legacy_compression_method : UInt8
  extensions : Extension<6..2^16-1>
  deriving @[expose] DecidableEq

public instance : Codec ServerHello :=
  Codec.ofFields
    (fun s => (s.legacy_version, s.random, s.legacy_session_id_echo, s.cipher_suite,
      s.legacy_compression_method, s.extensions))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩)

/-! ## signature_algorithms -/

/-- `enum { … (0xFFFF) } SignatureScheme`: two bytes. -/
public abbrev SignatureScheme := UInt16

namespace SignatureScheme

public def rsa_pkcs1_sha256 : SignatureScheme := 0x0401
public def rsa_pkcs1_sha384 : SignatureScheme := 0x0501
public def rsa_pkcs1_sha512 : SignatureScheme := 0x0601
public def ecdsa_secp256r1_sha256 : SignatureScheme := 0x0403
public def ecdsa_secp384r1_sha384 : SignatureScheme := 0x0503
public def ecdsa_secp521r1_sha512 : SignatureScheme := 0x0603
public def rsa_pss_rsae_sha256 : SignatureScheme := 0x0804
public def rsa_pss_rsae_sha384 : SignatureScheme := 0x0805
public def rsa_pss_rsae_sha512 : SignatureScheme := 0x0806
public def ed25519 : SignatureScheme := 0x0807
public def ed448 : SignatureScheme := 0x0808
public def ecdsa_brainpoolP256r1tls13_sha256 : SignatureScheme := 0x081A
public def ecdsa_brainpoolP384r1tls13_sha384 : SignatureScheme := 0x081B
public def ecdsa_brainpoolP512r1tls13_sha512 : SignatureScheme := 0x081C
public def sm2sig_sm3 : SignatureScheme := 0x0708
public def mldsa44 : SignatureScheme := 0x0904
public def mldsa65 : SignatureScheme := 0x0905
public def mldsa87 : SignatureScheme := 0x0906
public def slhdsa_sha2_128s : SignatureScheme := 0x0911
public def slhdsa_sha2_128f : SignatureScheme := 0x0912
public def slhdsa_sha2_192s : SignatureScheme := 0x0913
public def slhdsa_sha2_192f : SignatureScheme := 0x0914
public def slhdsa_sha2_256s : SignatureScheme := 0x0915
public def slhdsa_sha2_256f : SignatureScheme := 0x0916
public def slhdsa_shake_128s : SignatureScheme := 0x0917
public def slhdsa_shake_128f : SignatureScheme := 0x0918
public def slhdsa_shake_192s : SignatureScheme := 0x0919
public def slhdsa_shake_192f : SignatureScheme := 0x091a
public def slhdsa_shake_256s : SignatureScheme := 0x091b
public def slhdsa_shake_256f : SignatureScheme := 0x091c
public def rsa_pss_pss_sha256 : SignatureScheme := 0x0809
public def rsa_pss_pss_sha384 : SignatureScheme := 0x080a
public def rsa_pss_pss_sha512 : SignatureScheme := 0x080b
def rsa_pkcs1_sha1 : SignatureScheme := 0x0201
def ecdsa_sha1 : SignatureScheme := 0x0203

end SignatureScheme

public structure SignatureSchemeList where
  supported_signature_algorithms : SignatureScheme<2..2^16-2>
  deriving @[expose] DecidableEq

public instance : Codec SignatureSchemeList :=
  Codec.ofFields (·.supported_signature_algorithms) (⟨·⟩)

/-- The RSASSA-PKCS1-v1_5 and the legacy SHA-1 algorithms are not defined for signed TLS
handshake messages. -/
public def schemeIsLegalInCertificateVerify (scheme : SignatureScheme) : Bool :=
  ![SignatureScheme.rsa_pkcs1_sha256, SignatureScheme.rsa_pkcs1_sha384,
    SignatureScheme.rsa_pkcs1_sha512, SignatureScheme.rsa_pkcs1_sha1,
    SignatureScheme.ecdsa_sha1].contains scheme

/-! ## supported_groups -/

/-- `enum { … (0xFFFF) } NamedGroup`: two bytes. -/
public abbrev NamedGroup := UInt16

namespace NamedGroup

public def x25519 : NamedGroup := 0x001D
public def X25519MLKEM768 : NamedGroup := 0x11EC

end NamedGroup

/-- The groups, most preferred first. -/
public structure NamedGroupList where
  named_group_list : NamedGroup<2..2^16-1>
  deriving @[expose] DecidableEq

public instance : Codec NamedGroupList :=
  Codec.ofFields (·.named_group_list) (⟨·⟩)

/-- A group of the client's `supported_groups` that the server supports. -/
public abbrev SelectableGroup (supported offered : List NamedGroup) (g : NamedGroup) : Prop :=
  g ∈ offered ∧ g ∈ supported

/-! ## key_share -/

public structure KeyShareEntry where
  group : NamedGroup
  key_exchange : opaque<1..2^16-1>
  deriving @[expose] DecidableEq

public instance : Codec KeyShareEntry :=
  Codec.ofFields (fun e => (e.group, e.key_exchange)) (fun p => ⟨p.1, p.2⟩)

/-- The shares, in descending order of client preference. -/
public structure KeyShareClientHello where
  client_shares : KeyShareEntry<0..2^16-1>
  deriving @[expose] DecidableEq

public instance : Codec KeyShareClientHello :=
  Codec.ofFields (·.client_shares) (⟨·⟩)

/-- The client share that a ServerHello answers; the server's share is in the same group. -/
public abbrev SelectableClientShare (supported offered : List NamedGroup) (shares : List KeyShareEntry)
    (share : KeyShareEntry) : Prop :=
  share ∈ shares ∧ SelectableGroup supported offered share.group

/-- The `selected_group` of a HelloRetryRequest: a selectable group in which the client sent no
share. -/
public abbrev SelectableRetryGroup (supported offered : List NamedGroup) (shares : List KeyShareEntry)
    (g : NamedGroup) : Prop :=
  SelectableGroup supported offered g ∧ ∀ share ∈ shares, share.group ≠ g

/-! ## server_name -/

/-- `enum { host_name(0), (255) } NameType`: one byte. -/
public abbrev NameType := UInt8

public def NameType.host_name : NameType := 0

public structure ServerName where
  name_type : NameType
  name : opaque<1..2^16-1>
  deriving @[expose] DecidableEq

public instance : Codec ServerName :=
  Codec.ofFields (fun s => (s.name_type, s.name)) (fun p => ⟨p.1, p.2⟩)

public structure ServerNameList where
  server_name_list : ServerName<1..2^16-1>
  deriving @[expose] DecidableEq

public instance : Codec ServerNameList :=
  Codec.ofFields (·.server_name_list) (⟨·⟩)

/-! ## application_layer_protocol_negotiation -/

/-- A protocol name: a non-empty byte string. -/
public abbrev ProtocolName := opaque<1..2^8-1>

/-- The protocols, most preferred first. -/
public structure ProtocolNameList where
  protocol_name_list : ProtocolName<2..2^16-1>
  deriving @[expose] DecidableEq

public instance : Codec ProtocolNameList :=
  Codec.ofFields (·.protocol_name_list) (⟨·⟩)

/-- A protocol name that the client advertised and the server supports. -/
public abbrev SelectableProtocol (supported advertised : List (List UInt8)) (p : List UInt8) : Prop :=
  p ∈ advertised ∧ p ∈ supported

/-! ## Content types -/

/-- `enum { … (255) } ContentType`: one byte. -/
public abbrev ContentType := UInt8

namespace ContentType

def change_cipher_spec : ContentType := 20
public def alert : ContentType := 21
public def handshake : ContentType := 22
public def application_data : ContentType := 23

end ContentType

/-! ## Alerts -/

/-- `enum { … (255) } AlertDescription`: one byte. -/
public abbrev AlertDescription := UInt8

namespace AlertDescription

def close_notify : AlertDescription := 0
public def unexpected_message : AlertDescription := 10
public def bad_record_mac : AlertDescription := 20
public def record_overflow : AlertDescription := 22
public def handshake_failure : AlertDescription := 40
public def bad_certificate : AlertDescription := 42
public def unsupported_certificate : AlertDescription := 43
public def certificate_revoked : AlertDescription := 44
public def certificate_expired : AlertDescription := 45
public def certificate_unknown : AlertDescription := 46
public def illegal_parameter : AlertDescription := 47
public def unknown_ca : AlertDescription := 48
public def decode_error : AlertDescription := 50
public def decrypt_error : AlertDescription := 51
public def protocol_version : AlertDescription := 70
public def internal_error : AlertDescription := 80
def user_canceled : AlertDescription := 90
public def missing_extension : AlertDescription := 109
public def unsupported_extension : AlertDescription := 110

end AlertDescription

end Spec.Tlsext
