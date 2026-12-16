module

public import tls.Records.Keys
import all tls.Records.Protection
import all tls.Wire

/-!
# Reading TLS records

Sources: [RFC 9846 §5](https://www.rfc-editor.org/rfc/rfc9846#section-5)
and [§6.1](https://www.rfc-editor.org/rfc/rfc9846#section-6.1).
-/

namespace Spec.TlsConn

open Spec.Tlsext
open Spec.Tlsrecord (Header)

/-- The contents of an opened server record. -/
public inductive RecordContent where
  /-- Handshake bytes, possibly spanning message boundaries. -/
  | handshake (bytes : List UInt8)
  /-- The alert level and description, still unchecked. -/
  | alert (bytes : List UInt8)
  /-- Application data, possibly empty. -/
  | applicationData (bytes : List UInt8)
  /-- A compatibility record consumed by the record layer. -/
  | dropped

def RecordLayer.dropsCCS (r : RecordLayer) : Bool :=
  (r.sentChangeCipherSpec || r.readKeys.isSome) && !r.receivedKeyUpdate

def checkHeader (r : RecordLayer) (h : Header) : Except Failure Unit := do
  if r.readKeys.isSome then
    -- OpenSSL deviates from RFC 9846 §5.1: with read keys installed, it checks the version
    -- even on a plaintext compatibility CCS. Only encrypted records may be checked (Appendix E).
    let allowed := [ContentType.application_data] ++
      (if r.dropsCCS then [ContentType.change_cipher_spec] else [])
    if let some alert := Spec.Tlsrecord.headerAlert allowed h then throw (.alert alert)
  else
    -- OpenSSL deviates from RFC 9846 §5.1: it checks the major version on plaintext records.
    if !r.dropsCCS && h.legacy_record_version / 256 != 3 then
      throw (if r.receivedRecord then .alert AlertDescription.protocol_version else .silent)
    if Spec.Tlsrecord.maxPlaintextLength < h.length.toNat then
      throw (.alert AlertDescription.record_overflow)

/-- Plaintext before the reader decides whether to deliver or discard the record. -/
inductive Fragment where
  /-- A compatibility change_cipher_spec. -/
  | skipped
  /-- The content type and its plaintext. -/
  | content (type : ContentType) (bytes : List UInt8)

def openFragment (r : RecordLayer) (h : Header) (bytes : List UInt8) :
    Except Failure (Fragment × Option TrafficKeys) := do
  if h.type == ContentType.change_cipher_spec && r.dropsCCS then
    if bytes != [1] then throw (.alert AlertDescription.unexpected_message)
    return (.skipped, r.readKeys)
  let some k := r.readKeys | return (.content h.type bytes, none)
  if hiv : 8 ≤ k.iv.length then
    let plain ← (Spec.Tlsrecord.unprotect k.secret.suite k.key k.iv hiv k.seq
      (Codec.encode h ++ bytes)).mapError (.alert ·)
    return (.content plain.type plain.content, some { k with seq := k.seq + 1 })
  else throw (.alert AlertDescription.internal_error)

/-- Consume the wire bytes once complete. Commit the read keys and counters only on acceptance. -/
def readWith {α : Type} (accept : State → Fragment → Except Failure α) : AlertOp (Option α) := do
  let st ← get
  let more : Op (Option α) := do
    modify ({ · with status.wantRead := true, transport.inputExhausted := true })
    return none
  let some (h, body) := decode (α := Header) st.transport.input | return ← more
  checkHeader st.records h
  if body.length < h.length.toNat then return ← more
  modify ({ · with transport.input := body.drop h.length.toNat, records.receivedRecord := true })
  let (fragment, keys) ← openFragment st.records h (body.take h.length.toNat)
  let item ← accept st fragment
  let empty := match fragment with
    | .skipped => true
    | .content _ bytes => bytes.isEmpty
  -- OpenSSL deviates from RFC 9846 §5: the 33rd consecutive empty or skipped record fails.
  if empty && 32 ≤ st.records.emptyRecords then throw (.alert AlertDescription.unexpected_message)
  modify ({ · with
    records.readKeys := keys
    records.emptyRecords := if empty then st.records.emptyRecords + 1 else 0 })
  return some item

/-- Deliver one server record. Incomplete input sets WANT_READ and returns `none`. -/
public def readRecord : AlertOp (Option RecordContent) := readWith fun st fragment => do
  let .content type bytes := fragment | return .dropped
  if type == ContentType.handshake then return .handshake bytes
  if type == ContentType.alert then return .alert bytes
  if st.records.readKeys.isSome then return .applicationData bytes
  -- OpenSSL deviates from RFC 9846 §5: an empty plaintext CCS is skipped while reading a header.
  if type == ContentType.change_cipher_spec && bytes.isEmpty
      && st.received.handshakeBytes.length < 4 then return .dropped
  -- OpenSSL deviates from RFC 9846 §5: before the ServerHello or a HelloRetryRequest, a
  -- change_cipher_spec of `01` gets unexpected_message instead of being dropped.
  throw (.alert AlertDescription.unexpected_message)

/-- After peer shutdown, discard one record before any further read fails. -/
-- Unspecified in RFC 9846 §6.1; OpenSSL's choice: a handshake read after the closure alert drops
-- one record, and the next one fails.
-- OpenSSL deviates from RFC 9846 §6.1: framing and protection checks still apply to that record,
-- so a malformed one gets a fatal alert instead of being ignored.
public def dropRecord : AlertOp Unit := do
  match (← get).alerts.serverClose with
  | .dropped => throw (.alert AlertDescription.internal_error)
  | .atAlert => pure ()
  | _ =>
    for _ in [:(← get).transport.input.length + 1] do
      let some fragment ← readWith (fun _ f => pure f) | return
      if let .content type bytes := fragment then
        if type != ContentType.alert && !bytes.isEmpty then
          modify ({ · with alerts.ignoredAlerts := 0 })
        break
  modify ({ · with alerts.serverClose := .dropped, status.wantRead := true })

end Spec.TlsConn
