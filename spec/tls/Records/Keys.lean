module

public import tls.Connection.State
import all tls.Wire

/-!
# Record protection keys

Sources: [RFC 9846 §5.3](https://www.rfc-editor.org/rfc/rfc9846#section-5.3)
and [§7.2](https://www.rfc-editor.org/rfc/rfc9846#section-7.2).
-/

namespace Spec.TlsConn

open Spec.Tlsext

/-- The AEAD key for this direction. -/
public def TrafficKeys.key (k : TrafficKeys) : List UInt8 :=
  (Spec.Tls13.writeKey k.secret.suite k.secret.secret).toList

/-- The static IV from which the per-record nonce is derived. -/
public def TrafficKeys.iv (k : TrafficKeys) : List UInt8 :=
  (Spec.Tls13.writeIv k.secret.suite k.secret.secret).toList

/-- The next traffic secret with its initial record sequence number. -/
public def TrafficKeys.next (k : TrafficKeys) : TrafficKeys :=
  let ⟨suite, secret⟩ := k.secret
  { secret := ⟨suite, Spec.Tls13.trafficUpdate suite secret⟩ }

/-- Install the server traffic secret and reset the per-key record counters. -/
public def installReadKeys (secret : Secret) : Op Unit :=
  modify ({ · with records.readKeys := some { secret }, records.emptyRecords := 0 })

/-- Advance the server traffic secret and retain any outstanding request for a response. -/
public def updateReadKeys (responseRequested : Bool) : AlertOp Unit := do
  let some keys := (← get).records.readKeys | throw (.alert AlertDescription.illegal_parameter)
  installReadKeys keys.next.secret
  modify fun st => { st with
    records.receivedKeyUpdate := true
    records.owesKeyUpdate := st.records.owesKeyUpdate || responseRequested }

/-- Advance the client traffic secret after sending the requested KeyUpdate. -/
public def updateWriteKeys : Op Unit := modify fun st => { st with
  records.owesKeyUpdate := false
  records.writeKeys := st.records.writeKeys.map TrafficKeys.next }

end Spec.TlsConn
