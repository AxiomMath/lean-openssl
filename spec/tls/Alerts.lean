module

public import tls.Records.Input
public import tls.Records.Output
import all tls.Wire

/-!
# Alerts and shutdown

Sources: [RFC 9846 §6](https://www.rfc-editor.org/rfc/rfc9846#section-6).
-/

namespace Spec.TlsConn

open Spec.Tlsext

/-- Write a fatal alert if the failure specifies one and the client's side is still open. -/
public def sendFatalAlert (reason : Failure) : Op (Option AlertDescription) := do
  let .alert description version := reason | return none
  if (← get).alerts.sentClose then return none
  if ← writeRecord ContentType.alert [2, description] version then return some description
  return none

/-- Validate an alert and classify peer closure. Return its record state and whether it is fatal. -/
-- OpenSSL deviates from RFC 9846 §6: before read keys are installed (before the ServerHello, and
-- after a HelloRetryRequest) it handles alerts by TLS 1.2 rules, and a read begun then keeps
-- them after TLS 1.3 keys are active, except inside a post-handshake message.
public def checkAlert (readBeganBeforeTls13 : Bool) (bytes : List UInt8) :
    AlertOp (Option (ServerClose × Bool)) := do
  let st ← get
  let buffer := st.received.handshakeBytes
  if (st.stage matches .connected) && !buffer.isEmpty &&
      (buffer.length < 4 || (st.received.messagePosition matches .headerHeld)) then
    throw (.alert AlertDescription.unexpected_message)
  -- OpenSSL deviates from RFC 9846 §6: an alert that is not two octets gets unexpected_message,
  -- not decode_error.
  let [level, description] := bytes | throw (.alert AlertDescription.unexpected_message)
  let tls13 := st.records.readKeys.isSome && !(readBeganBeforeTls13 && buffer.isEmpty)
  let ignored := if tls13 then description == AlertDescription.user_canceled else level == 1
  if ignored then
    let count := st.alerts.ignoredAlerts + 1
    modify ({ · with alerts.ignoredAlerts := count, alerts.lastIgnoredAlert := some description })
    -- OpenSSL deviates from RFC 9846 §6.1: the fifth consecutive ignored alert fails.
    if count == 5 then throw (.alert AlertDescription.unexpected_message)
  if tls13 && description == AlertDescription.user_canceled then return none
  let peerClose := if tls13 then ServerClose.atAlert else .closed
  if description == AlertDescription.close_notify && (tls13 || level == 1) then
    return some (peerClose, false)
  if level == 2 || tls13 then return some (peerClose, true)
  if description == 100 then throw (.alert AlertDescription.handshake_failure)
  if level != 1 then throw (.alert AlertDescription.illegal_parameter)
  return none

end Spec.TlsConn
