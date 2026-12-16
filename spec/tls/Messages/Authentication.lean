module

public import tls.Messages.Session
public import tls.ClientComp
public import tls.Messages.Validation
import tls.Messages.Extensions
import all tls.Messages.Session
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Server authentication and the client's final flight

Sources: [RFC 9846 §4.4](https://www.rfc-editor.org/rfc/rfc9846#section-4.4)
and [§4.5](https://www.rfc-editor.org/rfc/rfc9846#section-4.5). For reference identifier selection see
[RFC 9525 §6.1.1](https://www.rfc-editor.org/rfc/rfc9525#section-6.1.1).
Each successful read appends its message to the transcript.
- `verifyServerCertificate`: [RFC 9846 §4.5.1.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.1.3).
- `verifyServerSignature`: [RFC 9846 §4.5.2](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.2).
- `verifyServerFinished`: [RFC 9846 §4.5.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.3).
-/

namespace Spec.TlsConn

open Spec.Tlsext Spec.Tlsext.Presentation Spec.TlsClient

/-- Check the EncryptedExtensions against the accepted ClientHello. -/
public def readEncryptedExtensions (s : Session) (message : Handshake) :
    Except AlertDescription Session := do
  let block ← decodeWhole opaque<0..2^16-1> message.body.items
  let extensions ← readExtensions (sentExtensionTypes s.offer) .encrypted_extensions block.items
  check (encryptedExtensionsAreValid s.offer extensions) AlertDescription.decode_error
  return s.record message

/-- Check the CertificateRequest and retain its request context. -/
-- Unspecified in RFC 9846 §4.4.2 and §6.2; OpenSSL's choice of the order of the checks.
public def readCertificateRequest (s : Session) (message : Handshake) :
    Except AlertDescription Session := do
  -- Unspecified in RFC 9846 §4.4.2, which requires the server to send an empty context in the main
  -- handshake; OpenSSL's choice: it accepts a nonempty context and echoes it in the client's
  -- Certificate.
  let (context, rest) ← decodeField opaque<0..2^8-1> message.body.items
  let (block, rest) ← decodeField opaque<0..2^16-1> rest
  let data := extensionData (← readExtensions [] .certificate_request block.items)
  for t in [ExtensionType.signature_algorithms_cert, ExtensionType.signature_algorithms] do
    if let some d := data t then
      discard <| decodeWhole SignatureSchemeList d
  if let some d := data ExtensionType.certificate_authorities then
    -- OpenSSL deviates from RFC 9846 §4.3.4: it accepts an empty list, and reads each name as BER
    -- (the names are DER).
    let names ← decodeWhole opaque<1..2^16-1><0..2^16-1> d
    check (names.items.all fun n => match Spec.Asn1.readBer n.items with
        | some (t, []) => (Spec.X509.Name.ofTlv? t).isSome
        | _ => false)
      AlertDescription.decode_error
  -- §4.4.2 and §6.2.
  check (data ExtensionType.signature_algorithms).isSome AlertDescription.missing_extension
  check rest.isEmpty AlertDescription.decode_error
  return { s.record message with certificateRequest := some context.items }

/-- The certificate of a `CertificateEntry`. -/
-- OpenSSL deviates from RFC 9846 §4.5.1, which specifies DER. It accepts noncanonical BER
-- encodings of the outer certificate.
-- Unspecified in RFC 9846 §6.2; OpenSSL's choice: bytes after the certificate are decode_error.
def certificateOf (der : List UInt8) : Except AlertDescription Spec.X509.Certificate :=
  match Spec.X509.decodePrefix der with
  | some (c, []) => .ok c
  | some _ => .error AlertDescription.decode_error
  | none => .error AlertDescription.bad_certificate

/-- The certificates of the `certificate_list` `list`, each with its extensions checked; `sent`
are the types of the ClientHello. -/
-- Unspecified in RFC 9846 §4.5.1 and §6.2; OpenSSL's choice: one entry after the other, its
-- certificate before its extensions.
def certificateEntries (sent : List ExtensionType) :
    Nat → List UInt8 → Except AlertDescription (List Spec.X509.Certificate)
  | _, [] => .ok []
  | 0, _ :: _ => .error AlertDescription.decode_error
  | fuel + 1, list => do
    -- OpenSSL deviates from RFC 9846 §6.2: an empty cert_data gets bad_certificate, not
    -- decode_error.
    let (der, rest) ← decodeField opaque<0..2^24-1> list
    let c ← certificateOf der.items
    let (block, rest) ← decodeField opaque<0..2^16-1> rest
    let extensions ← readExtensions sent .certificate block.items
    -- §4.5.1.1 and §6.2: a signed_certificate_timestamp that the client did not request.
    check (extensionData extensions ExtensionType.signed_certificate_timestamp).isNone
      AlertDescription.unsupported_extension
    return c :: (← certificateEntries sent fuel rest)

/-- The certificates of a server's Certificate whose body is `body`, the end-entity certificate
first. -/
def readCertificateEntries (sent : List ExtensionType) (body : List UInt8) :
    Except AlertDescription (List Spec.X509.Certificate) := do
  let (context, rest) ← decodeField UInt8 body
  -- §4.5.1: the context of a server is empty.
  -- Unspecified in RFC 9846 §4.5.1 (the alert); OpenSSL's choice.
  check (context == 0) AlertDescription.decode_error
  -- §4.5.1.3: an empty Certificate.
  let list ← decodeWhole opaque<1..2^24-1> rest
  certificateEntries sent list.items.length list.items

/-- The alert for a failed validation of the server's certificate. -/
-- Unspecified in RFC 9846 §4.5.1.2 and §6.2; OpenSSL's choice among the certificate-related
-- alerts.
-- OpenSSL deviates from RFC 9846 §4.5.1.2 and §6.2: a failed signature gets decrypt_error and
-- `.unspecified` internal_error, neither certificate-related, and a certificate that is not yet
-- valid gets bad_certificate, not certificate_expired.
def certificateAlert : Spec.CertChain.Failure → AlertDescription
  | .noIssuer | .notCa => AlertDescription.unknown_ca
  | .purpose => AlertDescription.unsupported_certificate
  | .extension => AlertDescription.certificate_unknown
  | .unspecified => AlertDescription.internal_error
  | .weak | .identity | .notYetValid | .unreadableTime | .explicitParameters =>
    AlertDescription.bad_certificate
  | .revoked => AlertDescription.certificate_revoked
  | .signature => AlertDescription.decrypt_error
  | .expired => AlertDescription.certificate_expired

/-- The client's DRBGs, as the certificate checks draw from them. -/
-- A failed draw would raise internal_error here and fail the check in OpenSSL. After setup,
-- the client's request lengths and reseed counters stay within the DRBG limits.
def certificateDraws : Spec.CertChain.Draws ClientComp :=
  ⟨fun n => some <$> ClientComp.perform (.draw .privateDrbg n),
    fun n => some <$> ClientComp.perform (.draw .publicDrbg n), .loops⟩

/-- Validate the server's certificate message,
certification path and name at the call's time, then return the leaf public key. -/
public def verifyServerCertificate (cfg : Config) (now : Nat) (s : Session) (message : Handshake) :
    ClientComp (Session × Spec.Keys.PublicKey) := do
  let anchors := cfg.anchors.filterMap Spec.X509.decode
  -- Config.host supplies a DNS reference identifier (RFC 9525 §6.1.1).
  -- OpenSSL deviates from RFC 9525 §6.1.1: an IPv4 address as the host is a DNS-ID too, so it
  -- matches dNSName entries, wildcards included, and never an iPAddress entry.
  let reference := Spec.CertMatch.ReferenceIdentifier.dnsId cfg.host
  let endEntity :: others ← readCertificateEntries (sentExtensionTypes s.offer) message.body.items
    | .abort (.alert AlertDescription.decode_error)
  let path ← serverCertificatePath certificateDraws anchors others endEntity
    (Spec.Calendar.DateTime.ofSeconds now) reference
  let _ ← path.mapError certificateAlert
  match Spec.Keys.publicKey endEntity.tbsCertificate.subjectPublicKeyInfo with
  -- OpenSSL deviates from RFC 9846 §4.5.1.2: a leaf key for key agreement (X25519, X448) gets
  -- illegal_parameter, not a certificate-related alert.
  | some (.x25519 _) | some (.x448 _) => .abort (.alert AlertDescription.illegal_parameter)
  | some key => return (s.record message, key)
  | none => .abort (.alert AlertDescription.bad_certificate)

/-- Whether the algorithm `scheme` is one for the key `key`. -/
def schemeFitsKey : Spec.Keys.PublicKey → SignatureScheme → Bool
  | .rsa _ _, scheme => (rsaPssRsaeSchemes.lookup scheme).isSome
  | .rsaPss _ _ _, scheme =>
    [SignatureScheme.rsa_pss_pss_sha256, SignatureScheme.rsa_pss_pss_sha384,
      SignatureScheme.rsa_pss_pss_sha512].contains scheme
  | .ec c _, scheme => (ecdsaSchemes.lookup scheme).any (·.1 == c)
  | .ed25519 _, scheme => scheme == SignatureScheme.ed25519
  | .ed448 _, scheme => scheme == SignatureScheme.ed448
  | .sm2 _, scheme => scheme == SignatureScheme.sm2sig_sm3
  | .dsa _, _ | .ecBinary _ _, _ | .x25519 _, _ | .x448 _, _ => false
  | .slhDsa P _, scheme =>
    [(Spec.SlhDsa.SLH_DSA_SHA2_128s, SignatureScheme.slhdsa_sha2_128s),
      (Spec.SlhDsa.SLH_DSA_SHA2_128f, SignatureScheme.slhdsa_sha2_128f),
      (Spec.SlhDsa.SLH_DSA_SHA2_192s, SignatureScheme.slhdsa_sha2_192s),
      (Spec.SlhDsa.SLH_DSA_SHA2_192f, SignatureScheme.slhdsa_sha2_192f),
      (Spec.SlhDsa.SLH_DSA_SHA2_256s, SignatureScheme.slhdsa_sha2_256s),
      (Spec.SlhDsa.SLH_DSA_SHA2_256f, SignatureScheme.slhdsa_sha2_256f),
      (Spec.SlhDsa.SLH_DSA_SHAKE_128s, SignatureScheme.slhdsa_shake_128s),
      (Spec.SlhDsa.SLH_DSA_SHAKE_128f, SignatureScheme.slhdsa_shake_128f),
      (Spec.SlhDsa.SLH_DSA_SHAKE_192s, SignatureScheme.slhdsa_shake_192s),
      (Spec.SlhDsa.SLH_DSA_SHAKE_192f, SignatureScheme.slhdsa_shake_192f),
      (Spec.SlhDsa.SLH_DSA_SHAKE_256s, SignatureScheme.slhdsa_shake_256s),
      (Spec.SlhDsa.SLH_DSA_SHAKE_256f, SignatureScheme.slhdsa_shake_256f)].lookup P == some scheme
  | .mlDsa P _, scheme =>
    [(Spec.Fips204.ML_DSA_44, SignatureScheme.mldsa44),
      (Spec.Fips204.ML_DSA_65, SignatureScheme.mldsa65),
      (Spec.Fips204.ML_DSA_87, SignatureScheme.mldsa87)].lookup P == some scheme

/-- Check the server's CertificateVerify
signature over the handshake transcript with its certified key. -/
public def verifyServerSignature (s : Session) (key : Spec.Keys.PublicKey) (message : Handshake) :
    ClientComp Session := do
  -- Unspecified in RFC 9846 §6.2; OpenSSL's choice: check the scheme before reading the signature.
  let (scheme, rest) ← decodeField SignatureScheme message.body.items
  check (schemeIsLegalInCertificateVerify scheme && schemeFitsKey key scheme)
    AlertDescription.illegal_parameter
  let offered := offeredSignatureAlgorithms s.offer
  -- Unspecified in RFC 9846 §4.5.2 and §6.2; OpenSSL's choice: handshake_failure.
  check (offered.contains scheme) AlertDescription.handshake_failure
  let signature ← decodeWhole opaque<0..2^16-1> rest
  let hash := Spec.Tls13.transcriptHash s.suite s.transcript
  check (← certificateVerifyIsValidWith certificateDraws.verifyEcdsa offered key hash ⟨scheme, signature⟩)
    AlertDescription.decrypt_error
  return s.record message

/-- Verify the server's Finished against the transcript. -/
public def verifyServerFinished (s : Session) (message : Handshake) : Except AlertDescription Session := do
  let data := message.body.items
  unless finishedIsValid s.suite s.serverHandshakeSecret.secret s.transcript data do
    if data.length != s.suite.hash.L then throw AlertDescription.decode_error
    throw AlertDescription.decrypt_error
  return s.record message

/-- Encode the empty Certificate for the requested context. -/
public def emptyCertificate (context : List UInt8) : Option (List UInt8) := do
  let message : Certificate := ⟨← vectorOf? context, ← vectorOf? []⟩
  handshake? HandshakeType.certificate (Codec.encode message)

/-- Encode the client's Finished over the transcript including any client Certificate. -/
public def clientFinished (s : Session) (certificate : List (List UInt8)) : Option (List UInt8) :=
  let data := Spec.Tls13.verifyData s.suite s.clientHandshakeSecret.secret
    (s.transcript ++ certificate.flatten)
  handshake? HandshakeType.finished data.toList

end Spec.TlsConn
