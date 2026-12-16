import Std.Async.TCP
import Std.Async.DNS
import Std.Time
import Spec

/-! A TLS connection over a TCP socket, through the calls of a verified implementation of
spec/tls. -/

open Std.Async Std.Net Spec Spec.TlsConn

/-- The time in nanoseconds since 1970. -/
def nanosecondsSinceEpoch : IO Nat :=
  return (← (Std.Time.Timestamp.now : IO _)).toNanosecondsSinceUnixEpoch.val.toNat

/-- The value of `c`, with random bytes from the OS and the time `now`. -/
def Spec.HostComp.runIO {α : Type} (now : Nat) : HostComp α → IO α
  | .pure a => return a
  | .call .randomByte next => do
    let bytes ← IO.getRandomBytes 1
    (next (bytes.get! 0)).runIO now
  | .call .clock next => (next now).runIO now

def openSocket (host : String) (port : UInt16) : Async TCP.Socket.Client := do
  let some (.v4 address) := (← DNS.getAddrInfo host (toString port)).find? (· matches .v4 _)
    | throw (IO.userError s!"no IPv4 address for {host}")
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 { addr := address, port })
  return socket

structure Connection where
  /-- A call of the implementation, on its state. -/
  call : Call → IO Result
  /-- Read the implementation's events on demand to diagnose handshake failures. -/
  events : IO (List Event)
  socket : TCP.Socket.Client

def Connection.create {address : Vector UInt8 4} (verified : VerifiedImplementation address)
    (config : Config) (socket : TCP.Socket.Client) : IO Connection := do
  let impl := verified.impl
  let .done st ← (impl.setup config).runIO (← nanosecondsSinceEpoch)
    | throw (IO.userError "the implementation loops")
  let state ← IO.mkRef st
  let call (c : Call) : IO Result := do
    let .done (st, result) ← (impl.step (← state.get) c).runIO (← nanosecondsSinceEpoch)
      | throw (IO.userError "the implementation loops")
    state.set st
    return result
  return { call, events := impl.extractEvents <$> state.get, socket }

def Connection.sendOutput (connection : Connection) : Async Unit := do
  repeat
    let .retBytes length bytes ← connection.call (.bioRead 65536) | return
    if length ≤ 0 then return
    connection.socket.send (ByteArray.mk bytes.toArray)

/-- `false` if the peer closed the socket. -/
def Connection.receiveInput (connection : Connection) : Async Bool := do
  let some bytes ← connection.socket.recv? 65536 | return false
  if bytes.size == 0 then return false
  discard <| connection.call (.bioWrite bytes.toList)
  return true

def Spec.TlsConn.Result.returnValue : Result → Int
  | .ret value | .retBytes value _ | .retCount value _ => value

/-- Makes the call again while it wants to read and the peer sends more bytes. -/
partial def Connection.callUntilDone (connection : Connection) (call : Call) : Async Result := do
  let result ← connection.call call
  connection.sendOutput
  let .ret 2 ← connection.call (.getError result.returnValue) | return result
  if ← connection.receiveInput then connection.callUntilDone call else return result

def Connection.connect (connection : Connection) : Async Unit := do
  unless (← connection.callUntilDone .connect) == .ret 1 do
    let some (.failed (some alert)) := (← connection.events).getLast?
      | throw (IO.userError "TLS handshake failed without a client alert")
    if alert == Spec.Tlsext.AlertDescription.unknown_ca then
      throw (IO.userError (s!"TLS handshake failed (unknown_ca, alert {alert}). " ++
        "Check the certificate chain or set SSL_CERT_FILE to a trusted CA bundle."))
    throw (IO.userError s!"TLS handshake failed (client alert {alert})")

def Connection.write (connection : Connection) (data : List UInt8) : Async Unit :=
  discard <| connection.callUntilDone (.writeEx data)

partial def Connection.readUntilClosed (connection : Connection) : Async (List UInt8) := do
  let .retBytes 1 data ← connection.callUntilDone (.readEx 16384) | return []
  return data ++ (← connection.readUntilClosed)
