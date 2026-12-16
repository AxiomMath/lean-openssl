module

public import tls.Client
import all tls.Wire

/-!
# Driving the TLS client across library calls

Run to the next handshake receive, then feed complete records or messages to the client.
Connect and write finish at most one interrupted post-handshake message per call.

Sources: [RFC 9846 §5.1](https://www.rfc-editor.org/rfc/rfc9846#section-5.1) (framing)
and [§4.7](https://www.rfc-editor.org/rfc/rfc9846#section-4.7) (post-handshake messages).
-/

namespace Spec.TlsConn

open Spec.Tlsext

def runAction (op : ClientAction) : AlertOp op.Result :=
  match op with
  | .send messages => writeHandshakeFlight messages
  | .sendChangeCipherSpec => writeChangeCipherSpec
  | .setReadKeys secret => installReadKeys secret
  | .setWriteKeys secret => modify ({ · with records.writeKeys := some { secret } })
  | .updateReadKeys requested => updateReadKeys requested
  | .draw source count => do
    let some (bytes, rng) ← ((← get).rng.draw (← read) source count).run
      | throw (.alert AlertDescription.internal_error)
    modify ({ · with rng })
    return bytes
  | .now => return (← read).now

def runUntilReceive : ClientComp Unit → AlertOp Unit
  | .pure () => modify ({ · with stage := .connected })
  | .awaitMessage types next => modify ({ · with stage := .handshake ⟨types, next⟩ })
  | .action op next => do runUntilReceive (next (← runAction op))
  | .abort reason => throw reason
  | .loops => monadLift (loops : PartialComp Unit)

/-- Run to the next receive or completion. Failed ClientHello construction leaves the DRBGs
at the start of that flight. Host requests and previously sent records still take effect. -/
public def resume (program : ClientComp Unit) : AlertOp Unit := do
  let rng := (← get).rng
  try runUntilReceive program catch reason =>
    modify ({ · with rng })
    throw reason

/-- What the current call needs from the record stream. -/
public inductive Reading where
  /-- Run the initial handshake, consuming each complete message. -/
  | handshake
  /-- Buffer only enough records to finish the current post-handshake message. -/
  | restOfMessage
  /-- Read application data. A zero-byte read stops even at an empty application record. -/
  | applicationData (count : Nat) (beganBeforeTls13 : Bool)
  /-- Read up to the peer's close_notify. Application data is an error. -/
  | close

-- Unspecified in RFC 9846 §4; OpenSSL's body limits for the messages accepted by this client.
def messageLimits : List (HandshakeType × Nat) :=
  -- Length prefixes and bodies of the largest one- and two-byte vectors (§3.4).
  let vector8 := 1 + (2 ^ 8 - 1)
  let vector16 := 2 + (2 ^ 16 - 1)
  -- The application configures this limit for both certificate messages.
  let maxCertList := 16 * 1024
  open HandshakeType in
  [ (server_hello, 2 + 32 + (1 + 32) + 2 + 1 + vector16) -- §4.2.3, in field order
  , (encrypted_extensions, 20000) -- OpenSSL's fixed cap
  , (certificate_request, maxCertList), (certificate, maxCertList)
  , (certificate_verify, 2 + vector16) -- §4.5.2, scheme and signature
  , (finished, 64) -- fixed cap before checking the negotiated hash length
  , (new_session_ticket, 4 + 4 + vector8 + vector16 + vector16) -- §4.7.1
  , (key_update, 1) ] -- §4.7.3, one request byte

/-- Check type and length at the four-byte header. Return a message once its body is complete. -/
def splitMessage (types : List HandshakeType) (bytes : List UInt8) :
    Except AlertDescription (Option (Handshake × List UInt8)) := do
  let type :: hi :: mid :: lo :: _ := bytes | return none
  unless types.contains type do throw AlertDescription.unexpected_message
  let some limit := messageLimits.lookup type | throw AlertDescription.unexpected_message
  -- OpenSSL deviates from RFC 9846 §6: a body longer than any well-formed one (the limits from
  -- the message syntax above) gets illegal_parameter, not decode_error.
  if hi.toNat * 65536 + mid.toNat * 256 + lo.toNat > limit then
    throw AlertDescription.illegal_parameter
  return decode (α := Handshake) bytes

/-- The consumer of the next server handshake message, if the protocol is accepting one. -/
public def Stage.receiver? : Stage → Option Receiver
  | .handshake receiver => some receiver
  | .connected => some postHandshake
  | .start | .failed => none

def Reading.continues (goal : Reading) (st : State) : Bool :=
  match goal with
  | .handshake => (st.stage matches .handshake _)
  | .restOfMessage => (st.stage matches .connected) &&
      (splitMessage postHandshake.types st.received.handshakeBytes matches .ok none)
  | .applicationData .. => (st.stage matches .connected) && st.received.applicationData.isEmpty
  | .close => st.stage matches .connected

/-- Append handshake bytes, releasing a held header when more bytes arrive. -/
def appendHandshakeBytes (bytes : List UInt8) : Op Unit := do
  let st ← get
  let buffer := st.received.handshakeBytes ++ bytes
  let sawServerHello := buffer.length ≥ 4 && buffer.head? == some HandshakeType.server_hello
  set { st with
    received.handshakeBytes := buffer
    records.version := if sawServerHello then ProtocolVersion.tls1_2 else st.records.version
    received.messagePosition := match st.received.messagePosition with
      | .headerHeld => if bytes.isEmpty then .headerHeld else .outside
      | position => position
    alerts.ignoredAlerts := if bytes.isEmpty then st.alerts.ignoredAlerts else 0 }

/-- Consume one message, respecting post-handshake header holds and any owed KeyUpdate. -/
-- Unspecified in RFC 9846 §4.7; OpenSSL's choice: it enters the handshake and sends the response
-- on a post-handshake header, even before the whole message arrives.
def nextMessage (types : List HandshakeType) : AlertOp (Option Incoming) := do
  let st ← get
  let bytes := st.received.handshakeBytes
  if bytes.length < 4 || (st.received.messagePosition matches .headerHeld) then return none
  let connected := st.stage matches .connected
  -- OpenSSL deviates from RFC 9846 §6.1: it sends an owed KeyUpdate even after its own
  -- close_notify.
  if connected && !st.inMessage && st.records.owesKeyUpdate then
    sendKeyUpdate (.alert AlertDescription.internal_error)
    if bytes.length == 4 then
      modify ({ · with received.messagePosition := .headerHeld })
      return none
  match splitMessage types bytes with
  | .error alert => throw (.alert alert)
  | .ok none =>
    if connected then modify ({ · with received.messagePosition := .inside })
    return none
  | .ok (some (message, rest)) =>
    modify ({ · with received.handshakeBytes := rest, received.messagePosition := .outside })
    return some ⟨message, rest.isEmpty⟩

/-- Deliver one buffered message. Return whether the receiver consumed a message. -/
public def receiveMessage : AlertOp Bool := do
  let some receiver := (← get).stage.receiver? | return false
  let some message ← nextMessage receiver.types | return false
  let event := Event.serverMessage (parseServerMessage message)
  modify fun st => { st with events := st.events ++ [event] }
  resume (receiver.resume message)
  return true

/-- Deliver all complete messages in the handshake buffer. -/
public def drainMessages : AlertOp Unit := do
  for _ in [:(← get).received.handshakeBytes.length] do
    unless ← receiveMessage do break

/-- Read whole records until the goal is met, the peer closes, or more input is needed. -/
public def receiveRecords (goal : Reading) : AlertOp Unit := do
  -- Each iteration consumes a record. The last attempt can discover incomplete input.
  for _ in [:(← get).transport.input.length + 1] do
    let st ← get
    if st.receivedClose || !goal.continues st then break
    let some record ← readRecord | break
    -- Unspecified in RFC 9846 §5.1, which forbids the server to put other records inside a
    -- fragmented handshake message; OpenSSL's choice: it handles alerts and drops compatibility
    -- change_cipher_spec records there, except while a post-handshake header is incomplete or held.
    match record with
    | .dropped => pure ()
    | .alert bytes => receiveAlertRecord (goal matches .applicationData _ true) bytes
    | .applicationData bytes =>
      acceptApplicationData (goal matches .applicationData ..) bytes
      if goal matches .applicationData 0 _ then break
    | .handshake bytes =>
      appendHandshakeBytes bytes
      unless goal matches .restOfMessage do drainMessages

def receiveHandshake : AlertOp Unit := do
  if (← get).stage matches .start then resume (handshake (← get).cfg)
  unless (← get).stage matches .handshake _ do return
  if (← get).receivedClose then dropRecord
  else
    receiveRecords .handshake
    let st ← get
    if (st.stage matches .handshake _) && st.receivedClose then
      modify ({ · with status.wantRead := true })

/-- Advance the initial handshake or finish the one post-handshake message already in progress. -/
public def continueHandshake : AlertOp Unit := do
  unless (← get).inMessage do return ← receiveHandshake
  if (← get).receivedClose then dropRecord
  else
    let result ← liftM (m := Op) (receiveRecords .restOfMessage).run
    let closed := (← get).receivedClose
    if closed then modify ({ · with status.wantRead := true })
    ofExcept result
    unless closed do discard receiveMessage

/-- Run the handshake, then read up to `n` application bytes. Empty means the read stopped. -/
public def receiveApplicationData (n : Nat) : AlertOp (List UInt8) := do
  let beforeTls13 := (← get).records.readKeys.isNone
  receiveHandshake
  unless (← get).stage matches .connected do return []
  drainMessages
  receiveRecords (.applicationData n beforeTls13)
  let data := (← get).received.applicationData
  if n == 0 || data.isEmpty then return []
  modify ({ · with received.applicationData := data.drop n, status.wantRead := false })
  return data.take n

/-- Read until the peer closes its side or more input is needed. -/
public def receiveClose : AlertOp Unit := do
  -- Unspecified in RFC 9846 §6.1; OpenSSL's choice: unread application data fails shutdown.
  unless (← get).received.applicationData.isEmpty do
    throw (.alert Spec.Tlsext.AlertDescription.unexpected_message)
  clearWantRead
  drainMessages
  receiveRecords .close

/-- An SSL call that may stop with its caller-specific failure return. -/
public abbrev CallOp := OptionT Op

/-- Record a local call error and stop when the condition holds. -/
public def failIf (condition : Bool) : CallOp Unit := do
  if condition then
    modify ({ · with status.error := true })
    failure

/-- Start an SSL call with a fresh error status and reject a previously failed connection. -/
public def runCall {α : Type} (body : CallOp α) (stopped : α) : Op α := do
  let failed := (← get).stage matches .failed
  modify ({ · with status.error := failed })
  if failed then return stopped
  return (← body.run).getD stopped

/-- Run a protocol operation. A fatal error ends the connection and stops the call. -/
public def attempt {α : Type} (op : AlertOp α) : CallOp α := OptionT.mk do
  match ← op.run with
  | .ok value => return some value
  | .error reason =>
    failConnection reason
    return none

end Spec.TlsConn
