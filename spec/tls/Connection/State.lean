module

public import tls.ClientComp
public import tls.Events
public import tls.Random

/-!
# State between library calls

The protocol continuation lives in `Stage`. Records, buffered plaintext, shutdown and the
last call's status have separate lifetimes.

Sources: The record state covers change_cipher_spec
and record versions from [RFC 9846 §5](https://www.rfc-editor.org/rfc/rfc9846#section-5).
-/

namespace Spec.TlsConn

open Spec.Tlsext

/-- Which program should receive the next server message. -/
public inductive Stage where
  /-- Before the first connect. -/
  | start
  /-- The initial handshake is waiting for a message. -/
  | handshake (receiver : Receiver)
  /-- Application data and post-handshake messages are allowed. -/
  | connected
  /-- The connection has failed. -/
  | failed

/-- The two memory BIOs. -/
public structure Transport where
  /-- Server bytes waiting to be read. -/
  input : List UInt8 := []
  /-- A read exhausted the input and no bytes have arrived since. -/
  inputExhausted : Bool := false
  /-- Client bytes waiting for the application to drain them. -/
  output : List UInt8 := []

/-- The keys and record sequence number for one direction (RFC 9846 §5.3). -/
public structure TrafficKeys where
  /-- The current traffic secret. -/
  secret : Secret
  /-- The sequence number of the next record under these keys. -/
  seq : UInt64 := 0

/-- Protection and framing state shared by successive records. -/
public structure RecordLayer where
  /-- Keys for server records, once protected. -/
  readKeys : Option TrafficKeys := none
  /-- Keys for client records, once protected. -/
  writeKeys : Option TrafficKeys := none
  /-- The server requested a KeyUpdate response. -/
  owesKeyUpdate : Bool := false
  /-- The client has sent its compatibility change_cipher_spec. -/
  sentChangeCipherSpec : Bool := false
  /-- The server sent its first KeyUpdate. -/
  -- OpenSSL deviates from RFC 9846 §5: it drops CCS from the retry or ServerHello until then.
  receivedKeyUpdate : Bool := false
  /-- The version used for plaintext records. -/
  -- OpenSSL deviates from RFC 9846 §5.1: 0x0301 until the first ServerHello header arrives.
  version : ProtocolVersion := 0x0301
  /-- At least one whole server record has arrived. -/
  receivedRecord : Bool := false
  /-- Consecutive empty or dropped records under the current read keys. -/
  emptyRecords : Nat := 0

/-- How much of a post-handshake message the client has entered. -/
public inductive MessagePosition where
  /-- Between messages or still collecting the header. -/
  | outside
  /-- A KeyUpdate response held the four-byte header until more handshake bytes arrive. -/
  | headerHeld
  /-- The header was accepted and the body is incomplete. -/
  | inside

/-- Plaintext waiting for the protocol or the application. -/
public structure Received where
  /-- Unconsumed handshake bytes. -/
  handshakeBytes : List UInt8 := []
  /-- Progress through a post-handshake message. -/
  messagePosition : MessagePosition := .outside
  /-- Application data still available to read. -/
  applicationData : List UInt8 := []

/-- The server's shutdown and the record retained after it. -/
public inductive ServerClose where
  /-- The server's side is open. -/
  | notClosed
  /-- The closing alert's record is still held by the record layer. -/
  | atAlert
  /-- A close_notify or fatal alert closed the server's side. -/
  | closed
  /-- A read dropped a record after shutdown. The next read fails. -/
  | dropped

/-- Alert history and shutdown of each side. -/
public structure Alerts where
  /-- Consecutive alerts the client ignored. -/
  ignoredAlerts : Nat := 0
  /-- The last ignored alert, if any. -/
  lastIgnoredAlert : Option AlertDescription := none
  /-- The client sent close_notify. -/
  sentClose : Bool := false
  /-- Shutdown of the server's side. -/
  serverClose : ServerClose := .notClosed

/-- What the last library call left for getError. -/
public structure Status where
  /-- The call failed. -/
  error : Bool := false
  /-- The call stopped waiting for server bytes. -/
  wantRead : Bool := false

/-- A TLS client connection between two OpenSSL calls. -/
public structure State where
  /-- Configuration fixed at setup. -/
  cfg : Config
  /-- The client's DRBGs. -/
  rng : Rng
  /-- Progress of the protocol program. -/
  stage : Stage := .start
  /-- The memory BIOs. -/
  transport : Transport := {}
  /-- The record layer in both directions. -/
  records : RecordLayer := {}
  /-- Buffered handshake and application data. -/
  received : Received := {}
  /-- Alert and shutdown history. -/
  alerts : Alerts := {}
  /-- The last call's status. -/
  status : Status := {}
  /-- Observed events in order. -/
  events : List Event := []

/-- Whether a post-handshake message must finish before a connect or write can return. -/
public def State.inMessage (st : State) : Bool := st.received.messagePosition matches .inside

/-- Whether the connection can return from connect or write application data. -/
public def State.handshakeDone (st : State) : Bool :=
  (st.stage matches .connected) && !st.inMessage

/-- Whether the server has closed its side. -/
public def State.receivedClose (st : State) : Bool := !(st.alerts.serverClose matches .notClosed)

/-- A connection operation at the current call's address and time. -/
public abbrev Op := ReaderT Env (StateT State PartialComp)

/-- Clear WANT_READ when the client begins reading or writing again. -/
public def clearWantRead : Op Unit := modify ({ · with status.wantRead := false })

/-- A connection operation that can terminate the protocol with a fatal error. -/
public abbrev AlertOp := ExceptT Failure Op

/-- Deliver application plaintext and reset the consecutive-alert count on a nonempty record. -/
public def bufferApplicationData (bytes : List UInt8) : Op Unit := modify fun st => { st with
  received.applicationData := st.received.applicationData ++ bytes
  alerts.ignoredAlerts := if bytes.isEmpty then st.alerts.ignoredAlerts else 0 }

/-- Record a terminal failure and the alert sent to the peer, if any. -/
public def markFailed (alert : Option AlertDescription) : Op Unit := modify fun st => { st with
  stage := .failed, status.error := true, events := st.events ++ [.failed alert] }

end Spec.TlsConn
