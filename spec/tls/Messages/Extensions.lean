module

public import tls.Wire
import all tls.Wire

/-!
# Extension checks and decoding alerts

Sources: [RFC 9846 §4.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.3)
and [§6.2](https://www.rfc-editor.org/rfc/rfc9846#section-6.2).
- `knownExtensions`, `recognizedExtensionTypes`: [§4.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.3)
-/

namespace Spec.TlsClient

open Spec.Tlsext

/-- OpenSSL's receive contexts for a known extension. -/
public structure ServerExtensionRule where
  /-- The wire type. -/
  extensionType : ExtensionType
  /-- The TLS 1.3 server messages in which OpenSSL processes this type. -/
  messages : List ExtensionMessage
  /-- Whether a TLS 1.2 ServerHello may carry it. -/
  tls12ServerHello : Bool

/-- The known extensions in processing order. The final column permits a TLS 1.2 ServerHello. -/
-- Unspecified in RFC 9846 §4.3, which specifies the messages for each extension; OpenSSL's choice:
-- the processing order.
public def knownExtensions : List ServerExtensionRule :=
  open ExtensionType ExtensionMessage in
  [ ⟨renegotiation_info, [], true⟩
  -- OpenSSL deviates from RFC 9846 §4.3 (Table 1): a server_name in a CertificateRequest gets
  -- illegal_parameter.
  , ⟨server_name, [encrypted_extensions], true⟩
  , ⟨max_fragment_length, [encrypted_extensions], true⟩
  , ⟨srp, [], false⟩
  , ⟨ec_point_formats, [], true⟩
  , ⟨supported_groups, [encrypted_extensions], true⟩
  , ⟨session_ticket, [], true⟩
  , ⟨status_request, [certificate, certificate_request], true⟩
  , ⟨next_protocol_negotiation, [], true⟩
  , ⟨application_layer_protocol_negotiation, [encrypted_extensions], true⟩
  -- OpenSSL deviates from RFC 9846 §4.3 (Table 1): use_srtp is DTLS only, so one in an
  -- EncryptedExtensions gets illegal_parameter, not unsupported_extension.
  , ⟨use_srtp, [], false⟩
  , ⟨encrypt_then_mac, [], true⟩
  , ⟨signed_certificate_timestamp, [certificate, certificate_request], true⟩
  , ⟨extended_master_secret, [], true⟩
  , ⟨signature_algorithms_cert, [certificate_request], false⟩
  , ⟨post_handshake_auth, [], false⟩
  , ⟨client_certificate_type, [encrypted_extensions], true⟩
  , ⟨server_certificate_type, [encrypted_extensions], true⟩
  , ⟨signature_algorithms, [certificate_request], false⟩
  , ⟨supported_versions, [server_hello, hello_retry_request], false⟩
  , ⟨psk_key_exchange_modes, [], false⟩
  , ⟨key_share, [server_hello, hello_retry_request], false⟩
  , ⟨cookie, [hello_retry_request], false⟩
  , ⟨cryptopro, [], true⟩
  , ⟨compress_certificate, [certificate_request], false⟩
  , ⟨early_data, [encrypted_extensions, new_session_ticket], false⟩
  , ⟨certificate_authorities, [certificate_request], false⟩
  , ⟨encrypted_client_hello, [encrypted_extensions, hello_retry_request], false⟩
  , ⟨ech_outer_extensions, [], false⟩
  , ⟨pre_shared_key, [server_hello], false⟩ ]

public def recognizedExtensionTypes : List ExtensionType := knownExtensions.map (·.extensionType)

end Spec.TlsClient

namespace Spec.TlsConn

open Spec.Tlsext Spec.Tlsext.Presentation Spec.TlsClient

/-- Nothing, or the alert `a` if `ok` does not hold. -/
public def check (ok : Bool) (a : AlertDescription) : Except AlertDescription Unit :=
  if ok then .ok () else .error a

/-- The value at the start of `bytes` and the bytes after it, or decode_error. -/
public def decodeField (α : Type) [Codec α] (bytes : List UInt8) :
    Except AlertDescription (α × List UInt8) :=
  (decode bytes).elim (.error AlertDescription.decode_error) .ok

/-- The value that is all of `bytes`, or decode_error. -/
public def decodeWhole (α : Type) [Codec α] (bytes : List UInt8) : Except AlertDescription α :=
  (Codec.decodeExact bytes).elim (.error AlertDescription.decode_error) .ok

/-- The alert for an extension of type `t` in the message `m`, after extensions of the types
`seen`; `sent` are the types of the ClientHello. -/
def extensionAlert (sent : List ExtensionType) (m : ExtensionMessage) (seen : List ExtensionType)
    (t : ExtensionType) : Option AlertDescription :=
  match knownExtensions.find? (·.extensionType == t) with
  | none => none
  | some rule =>
    -- In a ServerHello, before it knows the version, OpenSSL also allows TLS 1.2's types.
    if !rule.messages.contains m && !(m == .server_hello && rule.tls12ServerHello) then
      some AlertDescription.illegal_parameter
    else if seen.contains t then some AlertDescription.illegal_parameter
    -- RFC 9846 §4.3 allows an unsolicited cookie in HelloRetryRequest. This check also passes
    -- renegotiation_info, signed_certificate_timestamp and, in ServerHello, cryptopro without
    -- a request. CertificateEntry checks signed_certificate_timestamp separately (§4.5.1.1).
    else if [ExtensionMessage.server_hello, .hello_retry_request, .encrypted_extensions,
          .certificate].contains m && ![ExtensionType.cookie, ExtensionType.renegotiation_info,
          ExtensionType.signed_certificate_timestamp].contains t
        && !sent.contains t && !(m == .server_hello && t == ExtensionType.cryptopro) then
      some AlertDescription.unsupported_extension
    else none

/-- Decode an extension block in wire order, stopping at the first disallowed or malformed entry. -/
public def readExtensions (sent : List ExtensionType) (kind : ExtensionMessage)
    (block : List UInt8) : Except AlertDescription (List Extension) := go block.length [] block
where
  go : Nat → List ExtensionType → List UInt8 → Except AlertDescription (List Extension)
    | _, _, [] => pure []
    | 0, _, _ :: _ => .error AlertDescription.decode_error
    | fuel + 1, seen, bytes => do
      let (ext, rest) ← decodeField Extension bytes
      if let some alert := extensionAlert sent kind seen ext.extension_type then throw alert
      return ext :: (← go fuel (ext.extension_type :: seen) rest)

end Spec.TlsConn
