import TlsLib.Connection
import TlsLib.Pem
import TlsReference

/-! `tls-app host`: one HTTPS request to `host`, through the calls of spec/tls. -/

open Std.Async Std.Net Spec.TlsConn
open Spec.Tlsext (NamedGroup)

def readTrustAnchors : IO (List (List UInt8)) := do
  let paths := (← IO.getEnv "SSL_CERT_FILE").toList ++
    ["/etc/ssl/certs/ca-certificates.crt", "/etc/ssl/cert.pem"]
  return ((← paths.mapM readPemCertificates).find? (· ≠ [])).getD []

/-- The groups and signature schemes that the client supports, the trust anchors that parse,
and `host`. -/
def clientConfig (host : String) (anchors : List (List UInt8)) : IO Config := do
  let anchors := anchors.filter (Spec.X509.decode · |>.isSome)
  let name := host.toUTF8.toList
  if h : 1 ≤ name.length ∧ name.length ≤ 255 then
    return ⟨supportedGroups, [NamedGroup.X25519MLKEM768], supportedSignatureAlgorithms, anchors,
      name, by decide, by decide, by decide, fun _ ha => (List.mem_filter.mp ha).2, h⟩
  else throw (IO.userError s!"not a host name: {host}")

def statusLine (response : List UInt8) : String :=
  (String.fromUTF8? ⟨(response.takeWhile (· != '\r'.toUInt8)).toArray⟩).getD ""

def getStatusLine (host : String) : Async String := do
  let config ← clientConfig host (← readTrustAnchors)
  -- The demo uses zero for the modeled DRBG address. Random bytes come from the OS.
  let client := TlsReference.verified #v[0, 0, 0, 0]
  let connection ← Connection.create client config (← openSocket host 443)
  connection.connect
  connection.write s!"GET / HTTP/1.1\r\nHost: {host}\r\nConnection: close\r\n\r\n".toUTF8.toList
  return statusLine (← connection.readUntilClosed)

def main (args : List String) : IO Unit := do
  try IO.println (← (getStatusLine (args.headD "axiommath.ai")).block)
  catch error =>
    IO.eprintln error
    IO.Process.exit 1
  -- On macOS, no thread may exit after a DNS lookup.
  IO.Process.exit 0
