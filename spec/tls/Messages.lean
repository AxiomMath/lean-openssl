module

public import tls.Messages.Authentication
public import tls.Messages.KeyExchange
import tls.Messages.Extensions
import all tls.Wire
import all tls.Wire.Presentation

/-!
# TLS handshake messages

Sources: [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846)
- `readNewSessionTicket`: [§4.7.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.7.1)
- `readKeyUpdate`: [§4.7.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.7.3)
-/

namespace Spec.TlsConn

open Spec.Tlsext Spec.Tlsext.Presentation

/-- Validate a NewSessionTicket. The client keeps no ticket. -/
public def readNewSessionTicket (message : Handshake) : Except AlertDescription Unit := do
  let (_, rest) ← decodeField (Vector UInt8 4 × Vector UInt8 4 × opaque<0..255> × opaque<1..2^16-1>)
    message.body.items
  let block ← decodeWhole opaque<0..2^16-1> rest
  let extensions ← readExtensions [] .new_session_ticket block.items
  if let some data := extensionData extensions ExtensionType.early_data then
    check (data.length == 4) AlertDescription.decode_error

/-- Validate a KeyUpdate and return whether the server requested a response. -/
public def readKeyUpdate (message : Handshake) : Except AlertDescription Bool :=
  match message.body.items with
  | [0] => .ok false
  | [1] => .ok true
  | [_] => .error AlertDescription.illegal_parameter
  | _ => .error AlertDescription.decode_error

end Spec.TlsConn
