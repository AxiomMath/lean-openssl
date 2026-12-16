module

public import tls.Alerts
public import tls.Messages
import all tls.Wire

/-! # The TLS 1.3 client
Each receive can suspend. The driver opens records with the current read keys and dispatches them
to the handlers below. Writes seal records with the current write keys. Alerts can arrive in either phase.

Sources:
- `handshake`: [RFC 9846 Appendix A.1](https://www.rfc-editor.org/rfc/rfc9846#appendix-A.1).
- `postHandshake`: [§4.7](https://www.rfc-editor.org/rfc/rfc9846#section-4.7).
- `sendKeyUpdate`, `sendApplicationData`: [§4.7.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.7.3).
- `acceptApplicationData`: [§5.1](https://www.rfc-editor.org/rfc/rfc9846#section-5.1).
- `receiveAlertRecord`, `sendCloseNotify`, `failConnection`: [§6](https://www.rfc-editor.org/rfc/rfc9846#section-6).
-/

namespace Spec.TlsConn
open Spec.Tlsext
open ClientComp (perform receive)

/-- Authenticate the server and establish application traffic keys through the
TLS handshake. The compatibility CCS is sent at most once. -/
public def handshake (cfg : Config) : ClientComp Unit := do
  let (hello, clientHello) ← buildClientHello cfg
  perform (.send [clientHello])
  let reply ← receive [HandshakeType.server_hello]
  let (hello, reply) ← match ← readHelloRetryRequest hello reply with
    | none => pure (hello, reply)
    | some retry => do
      -- Unspecified in RFC 9846 Appendix E.4; OpenSSL's choice: send CCS before building the retry.
      perform .sendChangeCipherSpec
      let (hello, clientHello) ← buildClientHello2 cfg hello retry
      perform (.send [clientHello])
      pure (hello, ← receive [HandshakeType.server_hello])
  let s ← readServerHello hello reply
  perform (.setReadKeys s.serverHandshakeSecret)
  let s ← readEncryptedExtensions s (← receive [HandshakeType.encrypted_extensions])

  let message ← receive [HandshakeType.certificate_request, HandshakeType.certificate]
  let (s, certificate) ← if message.msg_type == HandshakeType.certificate_request then do
      let s ← readCertificateRequest s message
      pure (s, ← receive [HandshakeType.certificate])
    else pure (s, message)
  let (s, key) ← verifyServerCertificate cfg (← perform .now) s certificate
  let s ← verifyServerSignature s key (← receive [HandshakeType.certificate_verify])
  let finished ← receive [HandshakeType.finished]
  finished.requireEndOfRecord
  let s ← verifyServerFinished s finished

  let certificate ← match s.certificateRequest with
    | none => pure []
    | some context => do pure [← orInternal (emptyCertificate context)]
  let finished ← orInternal (clientFinished s certificate)
  perform .sendChangeCipherSpec
  -- OpenSSL deviates from RFC 9846 Appendix A.1: in middlebox compatibility mode, its default, it
  -- switches to the handshake keys only here, so an alert about the server's flight goes out in
  -- plaintext.
  perform (.setWriteKeys s.clientHandshakeSecret)
  perform (.send (certificate ++ [finished]))
  perform (.setReadKeys s.serverApplicationSecret)
  perform (.setWriteKeys s.clientApplicationSecret)

/-- Handshake messages received under the application traffic keys. -/
public def postHandshake : Receiver where
  types := [HandshakeType.new_session_ticket, HandshakeType.key_update]
  resume message := do
    if message.msg_type == HandshakeType.new_session_ticket then readNewSessionTicket message
    else
      message.requireEndOfRecord
      let responseRequested ← readKeyUpdate message
      perform (.updateReadKeys responseRequested)

/-- Deliver application bytes only between complete handshake messages on an established connection. -/
public def acceptApplicationData (reading : Bool) (bytes : List UInt8) : AlertOp Unit := do
  let st ← get
  unless reading && (st.stage matches .connected) && st.received.handshakeBytes.isEmpty do
    throw (.alert AlertDescription.unexpected_message)
  bufferApplicationData bytes

/-- Answer an owed KeyUpdate on a post-handshake header or before writing application data. -/
-- OpenSSL deviates from RFC 9846 §4.7.3: it answers every update request; it does not bound its
-- epoch by 2^48-1.
public def sendKeyUpdate (onFailure : Failure) : AlertOp Unit := do
  unless (← get).records.owesKeyUpdate do return
  let some message := handshake? HandshakeType.key_update [0] | throw onFailure
  unless ← writeRecord ContentType.handshake message do throw onFailure
  updateWriteKeys

/-- Write protected application records. -/
public def sendApplicationData (finishingMessage : Bool) (bytes : List UInt8) : AlertOp Unit := do
  -- OpenSSL deviates from RFC 9846 §4.7.3: a write finishing a message defers the owed update.
  unless finishingMessage do sendKeyUpdate .silent
  for fragment in fragments bytes do
    unless ← writeRecord ContentType.application_data fragment do throw .silent

/-- A peer close_notify or fatal alert closes input. A peer fatal alert also fails the call. -/
public def receiveAlertRecord (legacy : Bool) (bytes : List UInt8) : AlertOp Unit := do
  let some (peerClose, fatal) ← checkAlert legacy bytes | return
  modify ({ · with alerts.serverClose := peerClose })
  if fatal then throw .silent

/-- Close the sending side. -/
public def sendCloseNotify : AlertOp Unit := do
  unless ← writeRecord ContentType.alert [1, AlertDescription.close_notify] do throw .silent
  modify ({ · with alerts.sentClose := true })

/-- End the connection and report the fatal alert actually sent, if any. -/
public def failConnection (reason : Failure) : Op Unit := do
  unless (← get).stage matches .failed do markFailed (← sendFatalAlert reason)

end Spec.TlsConn
