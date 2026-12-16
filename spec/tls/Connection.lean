module

public import tls.Calls
public import tls.Connection.Driver
import all tls.Wire

/-!
# OpenSSL calls on a TLS 1.3 client connection

`Client` describes the protocol. Here each library call drives it as far as that call allows
and returns the OpenSSL result. The memory BIO calls only move bytes.

Sources: [RFC 9846 §4.7.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.7.3) (KeyUpdate)
and [§6.1](https://www.rfc-editor.org/rfc/rfc9846#section-6.1) (shutdown).
-/

namespace Spec.TlsConn

open Spec.Tlsext

def bioWrite (bytes : List UInt8) : Op Result := do
  modify fun st => { st with
    transport.input := st.transport.input ++ bytes
    transport.inputExhausted := st.transport.inputExhausted && bytes.isEmpty }
  return .ret bytes.length

def bioRead (n : Nat) : Op Result := do
  if n == 0 then return .retBytes 0 []
  let output := (← get).transport.output
  if output.isEmpty then return .retBytes (-1) []
  let bytes := output.take n
  modify ({ · with transport.output := output.drop n })
  return .retBytes bytes.length bytes

def beginIO : CallOp Unit := do
  failIf ((← get).stage matches .start)
  clearWantRead

def completeHandshake : CallOp Unit := do
  attempt continueHandshake
  guard (← get).handshakeDone

def connect : CallOp Result := do
  unless (← get).handshakeDone do
    clearWantRead
    completeHandshake
  return .ret 1

def readEx (n : Nat) : CallOp Result := do
  beginIO
  guard !(← get).receivedClose
  let bytes ← attempt (receiveApplicationData n)
  guard !bytes.isEmpty
  return .retBytes 1 bytes

def writeEx (data : List UInt8) : CallOp Result := do
  beginIO
  failIf (← get).alerts.sentClose
  let finishingMessage := (← get).inMessage
  completeHandshake
  attempt (sendApplicationData finishingMessage data)
  return .retCount 1 data.length

def shutdown : CallOp Result := do
  -- Unspecified in RFC 9846 §6.1; OpenSSL's choice: while a post-handshake message is partly
  -- received, shutdown fails and sends no close_notify, and a write waits for the rest.
  failIf !(← get).handshakeDone
  let st ← get
  unless st.alerts.sentClose do
    attempt sendCloseNotify
    clearWantRead
    return .ret (if st.receivedClose then 1 else 0)
  unless st.receivedClose do
    -- Unspecified in RFC 9846 §6.1; OpenSSL's choice: a peer fatal alert also completes shutdown.
    let _ : Option Unit ← liftM (m := Op) (attempt receiveClose).run
    guard (← get).receivedClose
  return .ret 1

/-- The OpenSSL error code for a return value and the state left by the last call. -/
public def errorCode (st : State) (ret : Int) : Int :=
  if 0 < ret then 0
  else if st.status.error then 1
  else if st.status.wantRead && st.transport.inputExhausted then 2
  -- OpenSSL deviates from RFC 9846 §6: after an ignored alert other than close_notify, a
  -- close_notify gives 5, not 6, so a clean close looks like a truncation.
  else if st.receivedClose && st.alerts.lastIgnoredAlert.all (· == AlertDescription.close_notify)
    then 6
  else 5

def execute : Call → Op Result
  | .bioWrite bytes => bioWrite bytes
  | .bioRead n => bioRead n
  | .connect => runCall connect (.ret (-1))
  | .readEx n => runCall (readEx n) (.retBytes 0 [])
  | .writeEx data => runCall (writeEx data) (.retCount 0 0)
  | .shutdown => runCall shutdown (.ret (-1))
  | .getError ret => return .ret (errorCode (← get) ret)

/-- Execute one library call at the host's current time. -/
public def step (primaryDrbgAddress : Vector UInt8 4) (st : State) (call : Call) :
    PartialComp (State × Result) := do
  let env : Env := ⟨primaryDrbgAddress, ← HostComp.now⟩
  let (result, st) ← ((execute call).run env).run st
  return (st, result)

/-- Initialize the client's DRBGs and connection before its first library call. -/
public def setup (primaryDrbgAddress : Vector UInt8 4) (cfg : Config) : PartialComp State := do
  let env : Env := ⟨primaryDrbgAddress, ← HostComp.now⟩
  return { cfg, rng := ← Rng.setup env cfg }

end Spec.TlsConn
