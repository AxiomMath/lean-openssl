module

public import X509
public import tls.Wire
import all tls.Wire
import all tls.Wire.Presentation

/-!
# What the client reports

Events record the server messages and failures observed during a run.

Sources: The handshake and
CertificateEntry layouts are from [RFC 9846 §4](https://www.rfc-editor.org/rfc/rfc9846#section-4)
and [§4.5.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.1).
-/

namespace Spec.TlsConn

open Spec.Tlsext Spec.Tlsext.Presentation

/-- A handshake message of the server, decoded as far as its type goes, before the client checks
it. -/
public inductive ServerMessage where
  /-- A ServerHello or a HelloRetryRequest. -/
  | serverHello (hello : ServerHello)
  /-- An EncryptedExtensions. -/
  | encryptedExtensions
  /-- A CertificateRequest. -/
  | certificateRequest
  /-- A Certificate, with the certificates of its entries, as far as they decode. -/
  | certificate (certificates : List Spec.X509.Certificate)
  /-- A CertificateVerify, with its signature scheme. -/
  | certificateVerify (scheme : SignatureScheme)
  /-- A Finished. -/
  | finished
  /-- A NewSessionTicket. -/
  | newSessionTicket
  /-- A KeyUpdate. -/
  | keyUpdate
  /-- A message of the type `type` that does not decode. -/
  | other (type : HandshakeType)
  deriving @[expose] DecidableEq

/-- Read certificates up to the first bad entry, keeping one whose extensions are truncated. -/
def entryCertificates : Nat → List UInt8 → List Spec.X509.Certificate
  | 0, _ => []
  | fuel + 1, list => Id.run do
    let some (der, rest) := decode (α := opaque<0..2^24-1>) list | return []
    let some cert := Spec.X509.decode der.items | return []
    let some (_, rest) := decode (α := opaque<0..2^16-1>) rest | return [cert]
    return cert :: entryCertificates fuel rest

/-- Classify a framed message before checking its contents. -/
public def parseServerMessage (message : Handshake) : ServerMessage :=
  let type := message.msg_type
  let body := message.body.items
  if type = HandshakeType.server_hello then
    (Codec.decodeExact (α := ServerHello) body).elim (.other type) .serverHello
  else if type = HandshakeType.encrypted_extensions then .encryptedExtensions
  else if type = HandshakeType.certificate_request then .certificateRequest
  else if type = HandshakeType.certificate then
    match body with
    | 0 :: rest => ((Codec.decodeExact (α := opaque<1..2^24-1>) rest).map fun list =>
        .certificate (entryCertificates list.items.length list.items)).getD (.other type)
    | _ => .other type
  else if type = HandshakeType.certificate_verify then
    ((decode (α := SignatureScheme) body).map (.certificateVerify ·.1)).getD (.other type)
  else if type = HandshakeType.finished then .finished
  else if type = HandshakeType.new_session_ticket then .newSessionTicket
  else if type = HandshakeType.key_update then .keyUpdate
  else .other type

/-- What the client reports about a run besides the results. -/
public inductive Event where
  /-- The client receives the handshake message `message` of the server. -/
  | serverMessage (message : ServerMessage)
  /-- The connection fails, with the fatal alert `alert` that the client sends, if any. -/
  | failed (alert : Option AlertDescription)
  deriving @[expose] DecidableEq

end Spec.TlsConn
