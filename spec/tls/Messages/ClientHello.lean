module

public import tls.ClientComp
public import X25519MlKem768
import all tls.Wire
import all tls.Wire.Presentation

/-!
# ClientHello and key shares

Sources: [RFC 9846 §4.2.2](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.2)
and [RFC 10024 §4](https://www.rfc-editor.org/rfc/rfc10024#section-4).
- `tls12Extensions`: [IANA](https://www.iana.org/assignments/tls-extensiontype-values/tls-extensiontype-values.xhtml), [RFC 9846 Appendix D](https://www.rfc-editor.org/rfc/rfc9846#appendix-D).
-/

namespace Spec.TlsConn

open Spec.Tlsext Spec.Tlsext.Presentation
open Spec.Fips203 (dkLength ML_KEM_768)

/-- The private key corresponding to a ClientHello key share. -/
public inductive PrivateKey where
  /-- An X25519 scalar. -/
  | x25519 (scalar : Vector UInt8 32)
  /-- An ML-KEM-768 decapsulation key and an X25519 scalar. -/
  | x25519MlKem768 (dk : Vector UInt8 (dkLength ML_KEM_768)) (scalar : Vector UInt8 32)

/-- The client's offers and key shares while it waits for a ServerHello. -/
public structure Hello where
  /-- The first ClientHello. -/
  first : ClientHello
  /-- The HelloRetryRequest and second ClientHello, once the server has asked for a retry. -/
  retry : Option (ServerHello × ClientHello) := none
  /-- The shares of the most recent offer and their private keys. -/
  keys : List (KeyShareEntry × PrivateKey)

/-- The ClientHello that the ServerHello must answer. -/
public def Hello.offer (h : Hello) : ClientHello := (h.retry.map Prod.snd).getD h.first

/-- The encoded hellos in transcript order, including both ClientHellos on retry. -/
public def Hello.encodings (h : Hello) : Option (List (List UInt8)) := do
  let first ← handshake? HandshakeType.client_hello h.first.encode
  let some (retry, second) := h.retry | return [first]
  return [first, ← handshake? HandshakeType.server_hello (Codec.encode retry),
    ← handshake? HandshakeType.client_hello second.encode]

-- Unspecified in RFC 9846 §9.1, which requires AES-128-GCM and recommends the other two suites in
-- the default profile; OpenSSL's choice of order: AES-256-GCM, then ChaCha20-Poly1305, then
-- AES-128-GCM.
def cipherSuites : List CipherSuite :=
  open CipherSuite in [TLS_AES_256_GCM_SHA384, TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256]

/-- The three empty TLS 1.2 extensions in the offer. Their wire types are registered as
`session_ticket`, `encrypt_then_mac` and `extended_main_secret`. -/
-- Unspecified in RFC 9846 §4.2.2; OpenSSL's choice.
def tls12Extensions : List ExtensionType :=
  open ExtensionType in [session_ticket, encrypt_then_mac, extended_master_secret]

-- RFC 9846 §4.3 permits any order here. Only pre_shared_key, absent in this offer, must be last.
def makeOffer (cfg : Config) (random : Random) (sessionId : List UInt8)
    (shares : List KeyShareEntry) (cookie : Option (List UInt8)) :
    Option (ClientHello × List UInt8) := do
  let groups : NamedGroupList := ⟨← vectorOf? cfg.groups⟩
  let schemes : SignatureSchemeList := ⟨← vectorOf? cfg.signatureAlgorithms⟩
  let versions : SupportedVersions := ⟨← vectorOf? [ProtocolVersion.tls1_3]⟩
  let keyShare : KeyShareClientHello := ⟨← vectorOf? shares⟩
  -- OpenSSL deviates from RFC 6066 §3: this client sends the configured host verbatim in SNI,
  -- also an IP literal, a trailing dot or non-ASCII bytes.
  let names : ServerNameList := ⟨← vectorOf? [⟨NameType.host_name, ← vectorOf? cfg.host⟩]⟩
  let cookie ← match cookie with
    | none => some []
    | some data => (extension ExtensionType.cookie data).map ([·])
  let tls12 ← tls12Extensions.mapM (extension · [])
  let extensions := [← extension ExtensionType.supported_groups (Codec.encode groups)] ++ tls12 ++
    [← extension ExtensionType.signature_algorithms (Codec.encode schemes),
      ← extension ExtensionType.supported_versions (Codec.encode versions),
      ← extension ExtensionType.psk_key_exchange_modes [1, 1],
      ← extension ExtensionType.key_share (Codec.encode keyShare)] ++ cookie ++
    [← extension ExtensionType.server_name (Codec.encode names)]
  let hello : ClientHello := ⟨ProtocolVersion.tls1_2, random, ← vectorOf? sessionId,
    ← vectorOf? cipherSuites, ← vectorOf? [0], some (← vectorOf? extensions)⟩
  return (hello, ← handshake? HandshakeType.client_hello hello.encode)

def vector32? (bs : List UInt8) : Option (Vector UInt8 32) :=
  if h : bs.length = 32 then some ⟨bs.toArray, by simpa using h⟩ else none

-- Unspecified in RFC 10024 §4.1 and RFC 7748 §6.1; OpenSSL's choice of draws and their order: it
-- generates the ML-KEM key, which may not end, before it draws the X25519 key.
def keyShare (group : NamedGroup) : ClientComp (KeyShareEntry × PrivateKey) := do
  if group == NamedGroup.X25519MLKEM768 then
    let seed ← ClientComp.perform (.draw .privateDrbg 64)
    let d ← orInternal (vector32? (seed.take 32))
    let z ← orInternal (vector32? (seed.drop 32))
    if (Spec.Fips203.KeyGen_internal ML_KEM_768 d z).isNone then return ← .loops
    let a ← orInternal (vector32? (← ClientComp.perform (.draw .privateDrbg 32)))
    let some (share, dk) := Spec.X25519MlKem768.clientKeyGen d z a | return ← .loops
    return (⟨group, ← orInternal (vectorOf? share.toList)⟩, .x25519MlKem768 dk a)
  else if group == NamedGroup.x25519 then
    let a ← orInternal (vector32? (← ClientComp.perform (.draw .privateDrbg 32)))
    return (⟨group, ← orInternal (vectorOf? (Spec.X25519.publicKey a).toList)⟩, .x25519 a)
  else
    return ← .abort (.alert AlertDescription.internal_error)

/-- The shared secret of the client's key and the server's `key_exchange`. -/
public def PrivateKey.sharedSecret : PrivateKey → List UInt8 → Option (List UInt8)
  -- §7.4.2: abort on the all-zero shared secret.
  | .x25519 a, share =>
    (vector32? share).bind fun peer =>
      let k := Spec.X25519.sharedSecret a peer
      if Spec.X25519.isAllZero k then none else some k.toList
  | .x25519MlKem768 dk a, share =>
    (Spec.X25519MlKem768.clientDecaps dk a share).map (·.toList)

/-- Draw the client random, session ID and key shares, then encode the first ClientHello. -/
public def buildClientHello (cfg : Config) : ClientComp (Hello × List UInt8) := do
  let random ← ClientComp.perform (.draw .publicDrbg 32)
  let sessionId ← ClientComp.perform (.draw .publicDrbg 32)
  let keys ← cfg.keyShareGroups.mapM keyShare
  let random ← orInternal (vector32? random)
  let (offer, bytes) ← orInternal (makeOffer cfg random sessionId (keys.map Prod.fst) none)
  return (⟨offer, none, keys⟩, bytes)

/-- Reuse the first random and session ID. Generate a new share only if the retry requests one. -/
public def buildClientHello2 (cfg : Config) (hello : Hello) (retry : ServerHello) :
    ClientComp (Hello × List UInt8) := do
  let data := extensionData retry.extensions.items
  let keys ← match data ExtensionType.key_share with
    | none => pure hello.keys
    | some bytes => do
      let group ← orInternal (Codec.decodeExact (α := NamedGroup) bytes)
      pure [← keyShare group]
  let (offer, bytes) ← orInternal (makeOffer cfg hello.first.random
    hello.first.legacy_session_id.items (keys.map Prod.fst) (data ExtensionType.cookie))
  return ({ hello with retry := some (retry, offer), keys }, bytes)

end Spec.TlsConn
