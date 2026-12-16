module

public import tls.KeySchedule
public import tls.Random
public import tls.Wire

/-!
# The client's asynchronous program

A receive suspends the program. All other requests run in the current library call.

Sources: none
-/

namespace Spec.TlsConn

open Spec.Tlsext

/-- A framed handshake message and its position in the record that completed it. -/
public structure Incoming extends Handshake where
  /-- No handshake bytes follow this message in the same record. -/
  endsRecord : Bool

/-- Use the handshake body without its record-boundary metadata. -/
public instance : Coe Incoming Handshake := ⟨Incoming.toHandshake⟩

/-- A traffic secret and the suite that determines its hash. -/
public structure Secret where
  /-- The negotiated cipher suite. -/
  suite : Spec.Tls13.Suite
  /-- The traffic secret for this suite. -/
  secret : suite.hash.Digest

/-- How to end the connection after a fatal error. -/
public inductive Failure where
  /-- End the connection without sending an alert. -/
  | silent
  /-- Try to send a fatal alert, optionally overriding its plaintext record version. -/
  | alert (description : AlertDescription) (version : Option ProtocolVersion := none)

/-- An action the connection can perform without waiting for a server message. -/
public inductive ClientAction where
  /-- Send a flight of handshake messages in order. -/
  | send (messages : List (List UInt8))
  /-- Send the dummy change_cipher_spec once (RFC 9846 Appendix E.4). -/
  | sendChangeCipherSpec
  /-- Install the keys for subsequent server records. -/
  | setReadKeys (secret : Secret)
  /-- Install the keys for subsequent client records. -/
  | setWriteKeys (secret : Secret)
  /-- Advance the read keys and remember any requested KeyUpdate response. -/
  | updateReadKeys (responseRequested : Bool)
  /-- Draw bytes from the selected DRBG. -/
  | draw (source : RandomSource) (count : Nat)
  /-- Read the current library call's time in seconds since 1970. -/
  | now

/-- The value returned to the program by an immediate action. -/
public abbrev ClientAction.Result : ClientAction → Type
  | .draw .. => List UInt8
  | .now => Nat
  | _ => Unit

/-- A client program whose only suspension point is a handshake message. -/
public inductive ClientComp (α : Type) where
  /-- Finish with a value. -/
  | pure (value : α)
  /-- Wait for a message of one of the expected types, then resume. -/
  | awaitMessage (types : List HandshakeType) (next : Incoming → ClientComp α)
  /-- Perform an action and continue with its result. -/
  | action (op : ClientAction) (next : op.Result → ClientComp α)
  /-- End the connection with this error. -/
  | abort (reason : Failure)
  /-- Diverge during a cryptographic operation. -/
  | loops

namespace ClientComp

/-- Append a continuation to every successful path through the program. -/
public def bind {α β : Type} : ClientComp α → (α → ClientComp β) → ClientComp β
  | .pure value, f => f value
  | .awaitMessage types next, f => .awaitMessage types fun m => (next m).bind f
  | .action op next, f => .action op fun result => (next result).bind f
  | .abort reason, _ => .abort reason
  | .loops, _ => .loops

/-- Sequence client programs across message waits. -/
public instance : Monad ClientComp where
  pure := .pure
  bind := ClientComp.bind

/-- A failed message check raises its fatal alert. -/
public instance : MonadLift (Except AlertDescription) ClientComp where
  monadLift
    | .ok value => .pure value
    | .error alert => .abort (.alert alert)

/-- Wait for the next handshake message of one of the given types. -/
public def receive (types : List HandshakeType) : ClientComp Incoming := .awaitMessage types .pure

/-- Perform an immediate connection action. -/
public def perform (op : ClientAction) : ClientComp op.Result := .action op .pure

end ClientComp

/-- Fail the client if a bounded wire encoding could not be constructed. -/
public def orInternal {α : Type} : Option α → ClientComp α
  | some value => pure value
  | none => .abort (.alert AlertDescription.internal_error)

/-- A message changing the read keys must end its record (RFC 9846 §5.1). -/
public def Incoming.requireEndOfRecord (message : Incoming) : ClientComp Unit :=
  unless message.endsRecord do
    ClientComp.abort (.alert AlertDescription.unexpected_message)

/-- The expected message types and the client code waiting for that message. -/
public structure Receiver where
  /-- Types accepted as soon as the four-byte handshake header arrives. -/
  types : List HandshakeType
  /-- Continue with the complete message. -/
  resume : Incoming → ClientComp Unit

end Spec.TlsConn
