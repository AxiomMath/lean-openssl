module

public import tls.Records.Keys
import all tls.Records.Protection
import all tls.Wire

/-!
# Writing TLS records

Sources: [RFC 9846 §5](https://www.rfc-editor.org/rfc/rfc9846#section-5)
and [§4.7.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.7.3).
-/

namespace Spec.TlsConn

open Spec.Tlsext

def plaintext (type : ContentType) (version : ProtocolVersion) (bytes : List UInt8) : List UInt8 :=
  Codec.encode (⟨type, version, UInt16.ofNat bytes.length⟩ : Spec.Tlsrecord.Header) ++ bytes

-- Unspecified in RFC 9846 §5.4; OpenSSL's choice: no padding.
def appendRecord (type : ContentType) (version : Option ProtocolVersion) (st : State)
    (bytes : List UInt8) : Option State := do
  let append (record : List UInt8) := { st with transport.output := st.transport.output ++ record }
  if let some v := version then return append (plaintext type v bytes)
  let some k := st.records.writeKeys | return append (plaintext type st.records.version bytes)
  if h : 8 ≤ k.iv.length then
    let record ← Spec.Tlsrecord.protect k.secret.suite k.key k.iv h k.seq type bytes 0
    return { append record with records.writeKeys := some { k with seq := k.seq + 1 } }
  else none

/-- Emit one record. An explicit version selects plaintext. Failure emits no bytes. -/
public def writeRecord (type : ContentType) (content : List UInt8)
    (version : Option ProtocolVersion := none) : Op Bool :=
  modifyGet fun st => match appendRecord type version st content with
    | some next => (true, next)
    | none => (false, st)

public def fragments (bytes : List UInt8) : List (List UInt8) :=
  let n := Spec.Tlsrecord.maxPlaintextLength
  (List.range ((bytes.length + n - 1) / n)).map fun i => (bytes.drop (i * n)).take n

/-- Emit a handshake flight atomically. Only the retry ClientHello is fragmented. -/
public def writeHandshakeFlight (messages : List (List UInt8)) : AlertOp Unit := do
  let st ← get
  let retry := st.records.writeKeys.isNone && st.records.sentChangeCipherSpec
  let contents := if retry then messages.flatMap fragments else messages
  -- Unspecified in RFC 9846 §5.1; OpenSSL's choice: each final message occupies its own record.
  let some next := contents.foldlM (appendRecord ContentType.handshake none) st
    | throw (.alert AlertDescription.internal_error)
  set next

/-- Send the compatibility change_cipher_spec at most once (RFC 9846 Appendix E.4). -/
public def writeChangeCipherSpec : AlertOp Unit := do
  unless (← get).records.sentChangeCipherSpec do
    unless ← writeRecord ContentType.change_cipher_spec [1] (some ProtocolVersion.tls1_2) do
      throw (.alert AlertDescription.internal_error)
    modify ({ · with records.sentChangeCipherSpec := true })

end Spec.TlsConn
