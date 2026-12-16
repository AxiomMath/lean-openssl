module

public import tls.Messages.Extensions
public import tls.ClientComp
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Checking server hello messages against the client offer

Sources: [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846)
- `isHelloRetryRequest`, `serverHelloOf`: the `random` of a HelloRetryRequest
  ([§4.2.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.3))
- `offeredGroups`, `offeredShares`, `offeredSignatureAlgorithms`, `offeredProtocols`,
  `sentExtensionTypes`: the lists of a ClientHello
- `helloRetryRequestRandom`: §4.2.3
- `extensionsAnswer`:
  [§4.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.3)
- `checkServerHello`: [§4.2.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.3),
  [§4.3.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.1) and [§5.1](https://www.rfc-editor.org/rfc/rfc9846#section-5.1) for the alert record version
- `versionsCheck`: [§4.3.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.1)
- `helloRetryRequestIsValid`: [§4.2.4](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.4),
  [§4.3.2](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.2) and
  [§4.3.8](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.8)
- `serverShare`, `groupMatchesRetry`, `readServerShare`, `serverHelloIsValid`: [§4.3.8](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.8)
- `HelloFields`, `HelloFields.*`: [§4.2.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.3)
- `checkRetryFields`: [§4.2.4](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.4) and
  the reserved groups of [RFC 8701 §2](https://www.rfc-editor.org/rfc/rfc8701#section-2)
- `encryptedExtensionsAreValid`: [§4.4.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.4.1),
  with [RFC 7301 §3.1](https://www.rfc-editor.org/rfc/rfc7301#section-3.1) and the empty
  `server_name` of [RFC 6066 §3](https://www.rfc-editor.org/rfc/rfc6066#section-3)

The client supports the values that it offers, so it checks a value of the server with the
`Selectable…` rules of spec/tls/Wire, with its offer as both lists.
-/

namespace Spec.TlsClient

open Spec.Tlsext
open Presentation
open Spec.TlsConn (Failure check decodeField decodeWhole)

/-! ## The ServerHello -/

/-- The `random` of a HelloRetryRequest. -/
public def helloRetryRequestRandom : Random :=
  #v[0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8, 0x91,
    0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8, 0x33, 0x9c]

/-- The legacy version and random that identify a HelloRetryRequest. -/
-- OpenSSL deviates from RFC 9846 §4.2.3: a `random` of a HelloRetryRequest with a
-- `legacy_version` other than 0x0303 makes a ServerHello.
public def identifiesRetry (version : ProtocolVersion) (random : List UInt8) : Bool :=
  version == ProtocolVersion.tls1_2 && random == helloRetryRequestRandom.toList

/-- A ServerHello that is a HelloRetryRequest. -/
public def isHelloRetryRequest (sh : ServerHello) : Bool :=
  identifiesRetry sh.legacy_version sh.random.toList

/-- The ServerHello of a handshake message, also the one of a HelloRetryRequest. -/
public def serverHelloOf (message : List UInt8) : Option ServerHello :=
  (Codec.decodeExact (α := Handshake) message).bind fun m =>
    if m.msg_type = HandshakeType.server_hello then
      Codec.decodeExact (α := ServerHello) m.body.items
    else none

/-! ## What the client offered -/

public def offeredGroups (ch : ClientHello) : List NamedGroup :=
  (((extensionData ch.extensionList ExtensionType.supported_groups).bind
    (Codec.decodeExact (α := NamedGroupList))).map (·.named_group_list.items)).getD []

public def offeredShares (ch : ClientHello) : List KeyShareEntry :=
  (((extensionData ch.extensionList ExtensionType.key_share).bind
    (Codec.decodeExact (α := KeyShareClientHello))).map (·.client_shares.items)).getD []

public def offeredSignatureAlgorithms (ch : ClientHello) : List SignatureScheme :=
  (((extensionData ch.extensionList ExtensionType.signature_algorithms).bind
    (Codec.decodeExact (α := SignatureSchemeList))).map
      (·.supported_signature_algorithms.items)).getD []

def offeredProtocols (ch : ClientHello) : List (List UInt8) :=
  (((extensionData ch.extensionList ExtensionType.application_layer_protocol_negotiation).bind
    (Codec.decodeExact (α := ProtocolNameList))).map
      (·.protocol_name_list.items.map (·.items))).getD []

public def sentExtensionTypes (ch : ClientHello) : List ExtensionType :=
  ch.extensionList.map (·.extension_type)

/-! ## The server's answers -/

/-- The extensions of the message `m` answer the client's, which have the types `sent`. -/
public def extensionsAnswer (sent : List ExtensionType) (m : ExtensionMessage)
    (extensions : List Extension) : Bool :=
  decide (ExtensionsValid sent m (extensions.filter (sent.contains ·.extension_type)))
    && extensions.all fun e => sent.contains e.extension_type
      -- OpenSSL deviates from RFC 9846 §4.3 and RFC 8701 §3.1: in an EncryptedExtensions and a
      -- Certificate, it ignores the extensions of the types that it does not recognize (GREASE
      -- types included), also two of one type.
      || (m = .encrypted_extensions || m = .certificate)
        && !recognizedExtensionTypes.contains e.extension_type

/-- The server echoes the session ID in the offer. -/
public def sessionIdMatches (ch : ClientHello) (echo : List UInt8) : Bool :=
  echo == ch.legacy_session_id.items

/-- A suite the client offered and supports. -/
public def suiteWasOffered (ch : ClientHello) (suite : CipherSuite) : Bool :=
  decide (SelectableCipherSuite ch.cipher_suites.items ch.cipher_suites.items suite)

/-- A retry fixes the suite of the subsequent ServerHello. -/
public def suiteMatchesRetry (retry : Option ServerHello) (suite : CipherSuite) : Bool :=
  retry.all (·.cipher_suite == suite)

/-- A retry that requests a new key share fixes its group in the subsequent ServerHello. -/
def groupMatchesRetry (retry : Option ServerHello) (group : NamedGroup) : Bool :=
  retry.all fun hrr =>
    ((extensionData hrr.extensions.items ExtensionType.key_share).bind
      (Codec.decodeExact (α := NamedGroup))).all (· == group)

/-- The cookie is a nonempty, length-prefixed byte string. -/
public def validRetryCookie (data : List UInt8) : Bool :=
  (Codec.decodeExact (α := opaque<1..2^16-1>) data).isSome

/-- A HelloRetryRequest that changes the ClientHello `ch`. -/
public def helloRetryRequestIsValid (ch : ClientHello) (hrr : ServerHello) : Bool :=
  let data := extensionData hrr.extensions.items
  (data ExtensionType.supported_versions).bind (Codec.decodeExact (α := ProtocolVersion))
      == some ProtocolVersion.tls1_3
    && sessionIdMatches ch hrr.legacy_session_id_echo.items
    && suiteWasOffered ch hrr.cipher_suite
    && hrr.legacy_compression_method == 0
    && extensionsAnswer (sentExtensionTypes ch ++ [ExtensionType.cookie])
      .hello_retry_request hrr.extensions.items
    && (data ExtensionType.cookie).all validRetryCookie &&
    match data ExtensionType.key_share with
    | some data => (Codec.decodeExact (α := NamedGroup) data).any fun g =>
        decide (SelectableRetryGroup (offeredGroups ch) (offeredGroups ch) (offeredShares ch) g)
    | none => (data ExtensionType.cookie).isSome

public def serverShare (sh : ServerHello) : Option KeyShareEntry :=
  (extensionData sh.extensions.items ExtensionType.key_share).bind
    (Codec.decodeExact (α := KeyShareEntry))

/-- The fields available after reading the hello and its extensions in wire order. -/
public structure HelloFields where
  /-- The legacy protocol version. -/
  version : ProtocolVersion
  /-- The random used to recognize retries and construct the transcript. -/
  random : Random
  /-- The echoed session ID. -/
  sessionId : List UInt8
  /-- The server's chosen cipher suite. -/
  suite : CipherSuite
  /-- The legacy compression method. -/
  compression : UInt8
  /-- Extensions in wire order. -/
  extensions : List Extension

/-- Whether the legacy version and random identify a retry. -/
public def HelloFields.isRetry (f : HelloFields) : Bool := identifiesRetry f.version f.random.toList

/-- The checks of the data of a `supported_versions` of a ServerHello or a HelloRetryRequest. -/
def versionsCheck (d : List UInt8) : Except AlertDescription Unit := do
  check (d.length == 2) AlertDescription.decode_error
  check (d == Codec.encode ProtocolVersion.tls1_3) AlertDescription.illegal_parameter

/-- Read the selected group before its key bytes, so an unoffered group wins over a length error. -/
def readServerShare (ch : ClientHello) (retry : Option ServerHello) (data : Option (List UInt8)) :
    Except AlertDescription KeyShareEntry := do
  -- OpenSSL deviates from RFC 9846 §6.2 (missing_extension) for a ServerHello without a
  -- share: the client offers no PSK mode without one.
  let some bytes := data | throw AlertDescription.illegal_parameter
  let (group, rest) ← decodeField NamedGroup bytes
  check ((offeredShares ch).any (·.group == group)) AlertDescription.illegal_parameter
  let keyExchange ← decodeWhole opaque<1..2^16-1> rest
  check ((offeredGroups ch).contains group && groupMatchesRetry retry group)
    AlertDescription.illegal_parameter
  return ⟨group, keyExchange⟩

-- A field check normally sends its alert with the default record version.
local instance : MonadLift (Except AlertDescription) (Except Failure) where
  monadLift := Except.mapError fun alert => .alert alert

/-- Check the TLS 1.3 ServerHello in the order that determines the first alert, and return its share. -/
-- Unspecified in RFC 9846 §4.2.3 and §6.2; OpenSSL's choice of check order.
public def checkServerHello (ch : ClientHello) (retry : Option ServerHello) (boundary : Bool)
    (f : HelloFields) : Except Failure KeyShareEntry := do
  let data := extensionData f.extensions
  match data ExtensionType.supported_versions with
  | some d =>
    -- OpenSSL deviates from RFC 9846 §4.2.3 and Appendix E.5: it accepts any legacy_version,
    -- not only 0x0303, since §4.3.1 says to ignore it here.
    -- OpenSSL deviates from RFC 9846 §5.1: a refused supported_versions uses the legacy
    -- version in the alert record, with 0x0303 for 0x0304.
    let recordVersion := if f.version == ProtocolVersion.tls1_3 then ProtocolVersion.tls1_2 else f.version
    (versionsCheck d).mapError fun a => Failure.alert a (some recordVersion)
  -- OpenSSL deviates from RFC 9846 §4.2.3 and §4.2.4: without supported_versions it takes
  -- legacy_version, including 0x0304, also after a HelloRetryRequest. For a downgrade sentinel it
  -- sends protocol_version (Appendix E.1).
  | none => check (f.version == ProtocolVersion.tls1_3) AlertDescription.protocol_version
  check (f.compression == 0) AlertDescription.illegal_parameter
  check (sessionIdMatches ch f.sessionId) AlertDescription.illegal_parameter
  let known (e : Extension) := recognizedExtensionTypes.contains e.extension_type
  check (f.extensions.all fun e => !known e || decide (SpecifiedFor e.extension_type .server_hello))
    AlertDescription.illegal_parameter
  check (f.extensions.all known) AlertDescription.unsupported_extension
  -- §5.1: a message that changes the keys must end its record.
  check boundary AlertDescription.unexpected_message
  check (suiteWasOffered ch f.suite && suiteMatchesRetry retry f.suite) AlertDescription.illegal_parameter
  return ← readServerShare ch retry (data ExtensionType.key_share)

/-- Check an already decoded ServerHello against the offer, at a record boundary. -/
public def serverHelloIsValid (ch : ClientHello) (retry : Option ServerHello) (sh : ServerHello) : Bool :=
  extensionsAnswer (sentExtensionTypes ch) .server_hello sh.extensions.items &&
    (checkServerHello ch retry true ⟨sh.legacy_version, sh.random, sh.legacy_session_id_echo.items,
      sh.cipher_suite, sh.legacy_compression_method, sh.extensions.items⟩).toBool

/-- The first failing field of a rejected HelloRetryRequest. -/
-- OpenSSL deviates from RFC 9846 §4.2.4: it checks a HelloRetryRequest's extensions (in
-- `readHello`, then their types here) before its legacy_session_id_echo, cipher_suite and
-- legacy_compression_method.
public def checkRetryFields (ch : ClientHello) (retry : Option ServerHello) (f : HelloFields) :
    Except AlertDescription Unit := do
  let data := extensionData f.extensions
  check (f.extensions.all fun e => recognizedExtensionTypes.contains e.extension_type)
    AlertDescription.unsupported_extension
  check (f.compression == 0) AlertDescription.illegal_parameter
  check (sessionIdMatches ch f.sessionId) AlertDescription.illegal_parameter
  check (suiteWasOffered ch f.suite && suiteMatchesRetry retry f.suite) AlertDescription.illegal_parameter
  if let some d := data ExtensionType.supported_versions then versionsCheck d
  if let some d := data ExtensionType.key_share then
    let (g, _) ← decodeField NamedGroup d
    -- OpenSSL checks GREASE groups (RFC 8701 §2) before the length.
    let grease := g &&& 0x0f0f == 0x0a0a && g >>> 8 == g &&& 0xff
    check (!grease) AlertDescription.illegal_parameter
    check (d.length == 2) AlertDescription.decode_error
    check (!(offeredShares ch).any (·.group == g)) AlertDescription.illegal_parameter
    check ((offeredGroups ch).contains g) AlertDescription.illegal_parameter
  if let some d := data ExtensionType.cookie then
    check (validRetryCookie d) AlertDescription.decode_error
  check (data ExtensionType.supported_versions).isSome AlertDescription.missing_extension
  -- §4.2.4: a HelloRetryRequest that does not change the ClientHello.
  check ((data ExtensionType.key_share).isSome || (data ExtensionType.cookie).isSome)
    AlertDescription.illegal_parameter

/-- The extensions of an EncryptedExtensions answer the client's, with a protocol that the client
advertised. -/
public def encryptedExtensionsAreValid (ch : ClientHello) (extensions : List Extension) : Bool :=
  extensionsAnswer (sentExtensionTypes ch) .encrypted_extensions extensions &&
    (extensionData extensions ExtensionType.server_name).all List.isEmpty &&
    match extensionData extensions ExtensionType.application_layer_protocol_negotiation with
    | none => true
    | some data =>
      match (Codec.decodeExact (α := ProtocolNameList) data).map (·.protocol_name_list.items) with
      | some [p] =>
        decide (SelectableProtocol (offeredProtocols ch) (offeredProtocols ch) p.items)
      | _ => false

end Spec.TlsClient
