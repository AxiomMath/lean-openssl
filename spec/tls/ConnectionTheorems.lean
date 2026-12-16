module

public import tls.Connection
import all HostComp
import all Partial
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Messages.HelloChecks
import all tls.Messages.KeyExchange
import all tls.Messages.Extensions
import all tls.Wire.Presentation
import all tls.Wire

/-!
# Examples for the TLS client calls and handshake framing
-/

namespace Spec.TlsConn

open Spec.Tlsext Spec.TlsClient

/-! ## Examples -/

private def callResult (st : State) (call : Call) : Partial Result :=
  let answers : Answers
    | .clock => fun _ => 0
    | .randomByte => fun _ => 0
  let result : PartialComp Result := Prod.snd <$> step #v[0, 0, 0, 0] st call
  HostComp.run answers result.run

-- A zero-length read succeeds on an empty BIO. A positive-length read would block.
example (cfg : Config) (rng : Rng) :
    let st : State := { cfg, rng }
    callResult st (.bioWrite [1, 2, 3]) = .done (.ret 3) ∧
    callResult st (.bioRead 0) = .done (.retBytes 0 []) ∧
    callResult st (.bioRead 5) = .done (.retBytes (-1) []) := ⟨rfl, rfl, rfl⟩

-- The initial error state distinguishes a positive result from a failed call with no error.
example (cfg : Config) (rng : Rng) :
    let st : State := { cfg, rng }
    callResult st (.getError 1) = .done (.ret 0) ∧
    callResult st (.getError (-1)) = .done (.ret 5) := ⟨rfl, rfl⟩

deriving instance DecidableEq for Except

-- Once the header is complete, the message type takes precedence over the length.
example :
    let types := [HandshakeType.finished]
    splitMessage types [2, 255, 255] = .ok none ∧
    splitMessage types [2, 255, 255, 255] = .error AlertDescription.unexpected_message ∧
    splitMessage types [20, 0, 0, 65] = .error AlertDescription.illegal_parameter := by
  decide +kernel

-- A malformed supported_versions wins over a bad compression method and a missing record
-- boundary. The alert carries the legacy version, with 0x0303 for 0x0304.
example (ch : ClientHello) :
    let fields (v : ProtocolVersion) : HelloFields :=
      ⟨v, Vector.replicate 32 0, [], CipherSuite.TLS_AES_128_GCM_SHA256, 1,
        [⟨ExtensionType.supported_versions, opaqueOf [3] (by decide)⟩]⟩
    checkServerHello ch none false (fields 0x0301) =
        .error (.alert AlertDescription.decode_error (some 0x0301)) ∧
      checkServerHello ch none false (fields 0x0304) =
        .error (.alert AlertDescription.decode_error (some 0x0303)) := ⟨rfl, rfl⟩

-- The record boundary takes precedence over the cipher suite and the missing key share.
example (ch : ClientHello) (suite : CipherSuite) :
    let fields : HelloFields :=
      ⟨ProtocolVersion.tls1_3, Vector.replicate 32 0, ch.legacy_session_id.items, suite, 0, []⟩
    checkServerHello ch none false fields = .error (.alert AlertDescription.unexpected_message) := by
  simp [checkServerHello, extensionData, sessionIdMatches, check, bind, Except.bind, liftM,
    monadLift]
  rfl

end Spec.TlsConn
