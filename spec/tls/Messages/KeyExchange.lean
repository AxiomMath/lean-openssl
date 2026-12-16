module

public import tls.Messages.HelloChecks
public import tls.Messages.ClientHello
public import tls.Messages.Session
import tls.Messages.Extensions
import all tls.Wire
import all tls.Wire.Presentation

/-!
# ServerHello and HelloRetryRequest

Sources: [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846)
- `readHello`: [§4.2.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.3)
  and [§4.2.4](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.4)
- `negotiateShare`: [§4.3.8](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.8) and
  [RFC 10024 §4.2](https://www.rfc-editor.org/rfc/rfc10024#section-4.2)
- `readHelloRetryRequest`: [§4.2.4](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.4)
- `readServerHello`: [§4.2.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.2.3) and
  [§4.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.1) for the transcript
-/

namespace Spec.TlsConn

open Spec.Tlsext Spec.Tlsext.Presentation Spec.TlsClient

/-- The server's answer to the last ClientHello with the body `body`, read up to the checks of
its extension block. -/
def readHello (h : Hello) (body : List UInt8) : Except AlertDescription HelloFields := do
  let (version, rest) ← decodeField ProtocolVersion body
  let (random, rest) ← decodeField Random rest
  let retry := identifiesRetry version random.toList
  -- §4.2.4: a second HelloRetryRequest.
  check (!retry || h.retry.isNone) AlertDescription.unexpected_message
  let (sessionId, rest) ← decodeField opaque<0..2^8-1> rest
  check (sessionId.items.length ≤ 32) AlertDescription.illegal_parameter
  let (suite, rest) ← decodeField CipherSuite rest
  let (compression, rest) ← decodeField UInt8 rest
  let block ← if rest.isEmpty && !retry then pure [] else
    (·.items) <$> decodeWhole opaque<0..2^16-1> rest
  let m := if retry then ExtensionMessage.hello_retry_request else .server_hello
  let extensions ← readExtensions (sentExtensionTypes h.offer) m block
  return ⟨version, random, sessionId.items, suite, compression, extensions⟩

/-- Derive the shared secret from the selected suite and the server's key share. -/
def negotiateShare (h : Hello) (suiteCode : CipherSuite) (share : KeyShareEntry) :
    Except AlertDescription (Spec.Tls13.Suite × List UInt8) := do
  let some suite := Spec.Tls13.cipherSuiteOf? suiteCode | throw AlertDescription.illegal_parameter
  let some (_, key) := h.keys.find? (·.1.group == share.group) | throw AlertDescription.illegal_parameter
  match key.sharedSecret share.key_exchange.items with
  | some z => return (suite, z)
  | none => throw (match key with
    -- §6.2: a value that is syntactically correct but semantically invalid.
    | .x25519 _ => AlertDescription.illegal_parameter
    -- OpenSSL deviates from RFC 10024 §§4.2–4.3: a wrong share length or all-zero X25519
    -- secret gets internal_error. Other ML-KEM decapsulation failures require internal_error.
    | .x25519MlKem768 _ _ => AlertDescription.internal_error)

/-- Recognize a retry and validate it before the client sends its compatibility record. -/
public def readHelloRetryRequest (hello : Hello) (message : Incoming) :
    Except AlertDescription (Option ServerHello) := do
  let body := message.body.items
  let some ((version, random), _) := decode (α := ProtocolVersion × Random) body | return none
  unless identifiesRetry version random.toList do return none
  let some sh := Codec.decodeExact (α := ServerHello) body | return none
  if hello.retry.isSome || !helloRetryRequestIsValid hello.first sh then
    let fields ← readHello hello body
    checkRetryFields hello.offer (hello.retry.map Prod.fst) fields
    throw AlertDescription.illegal_parameter
  return some sh

/-- Accept the ServerHello and start the negotiated transcript and key schedule. -/
public def readServerHello (hello : Hello) (message : Incoming) : ClientComp Session := do
  let fields ← readHello hello message.body.items
  let retry := hello.retry.map Prod.fst
  if fields.isRetry then
    checkRetryFields hello.offer retry fields
    return ← .abort (.alert AlertDescription.illegal_parameter)
  let share ← match checkServerHello hello.offer retry message.endsRecord fields with
    | .ok share => pure share
    | .error reason => .abort reason
  let (suite, sharedSecret) ← negotiateShare hello fields.suite share
  let some hellos := hello.encodings | return ← .abort (.alert AlertDescription.internal_error)
  -- OpenSSL deviates from RFC 9846 §4.1: the retry random alone excludes this ServerHello
  -- from the transcript, even when it was processed as an ordinary ServerHello.
  let encoded := if fields.random == helloRetryRequestRandom then [] else Codec.encode message.toHandshake
  return { offer := hello.offer, suite, sharedSecret,
           helloTranscript := Spec.Tls13.transcriptPrefix suite hellos ++ encoded }

end Spec.TlsConn
