module

public import tls.ClientComp

/-!
# The TLS 1.3 transcript and traffic secrets

Sources: [RFC 9846 §4.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.1)
and [§7.1](https://www.rfc-editor.org/rfc/rfc9846#section-7.1).
-/

namespace Spec.TlsConn

open Spec.Tlsext Spec.Tlsext.Presentation

/-- The transcript and key schedule after the ServerHello. -/
public structure Session where
  /-- The ClientHello accepted by the server. -/
  offer : ClientHello
  /-- The negotiated cipher suite. -/
  suite : Spec.Tls13.Suite
  /-- The shared secret of the key exchange. -/
  sharedSecret : List UInt8
  /-- The transcript through ServerHello, including any retry transcript rewrite. -/
  helloTranscript : List UInt8
  /-- The subsequent server messages, through the last one checked. -/
  serverMessages : List UInt8 := []
  /-- The certificate request context, if the server requested a certificate. -/
  certificateRequest : Option (List UInt8) := none

/-- The transcript through the last accepted server message. -/
public def Session.transcript (s : Session) : List UInt8 := s.helloTranscript ++ s.serverMessages

/-- Append the complete handshake encoding, including its four-byte header. -/
public def Session.record (s : Session) (message : Handshake) : Session :=
  { s with serverMessages := s.serverMessages ++ Codec.encode message }

def Session.handshakeSecret (s : Session) : s.suite.hash.Digest :=
  let early := Spec.Tls13.earlySecret s.suite (Spec.Tls13.zeroString s.suite)
  Spec.Tls13.handshakeSecret s.suite early s.sharedSecret

def Session.mainSecret (s : Session) : s.suite.hash.Digest :=
  Spec.Tls13.mainSecret s.suite s.handshakeSecret

/-- The server's handshake traffic secret. -/
public def Session.serverHandshakeSecret (s : Session) : Secret :=
  ⟨s.suite, Spec.Tls13.serverHandshakeTrafficSecret s.suite s.handshakeSecret s.helloTranscript⟩

/-- The client's handshake traffic secret. -/
public def Session.clientHandshakeSecret (s : Session) : Secret :=
  ⟨s.suite, Spec.Tls13.clientHandshakeTrafficSecret s.suite s.handshakeSecret s.helloTranscript⟩

/-- The server's application traffic secret over the transcript through its Finished. -/
public def Session.serverApplicationSecret (s : Session) : Secret :=
  ⟨s.suite, Spec.Tls13.serverApplicationTrafficSecret s.suite s.mainSecret s.transcript⟩

/-- The client's application traffic secret over the transcript through the server's Finished. -/
public def Session.clientApplicationSecret (s : Session) : Secret :=
  ⟨s.suite, Spec.Tls13.clientApplicationTrafficSecret s.suite s.mainSecret s.transcript⟩

end Spec.TlsConn
