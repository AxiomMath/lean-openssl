module

public import X509
public import tls.Wire
import all tls.Wire

/-!
# The configuration of the TLS 1.3 client

The application fixes these parameters before the first call. The groups and signature schemes
are those supported by this model.

Sources: [RFC 9846 §9.1](https://www.rfc-editor.org/rfc/rfc9846#section-9.1)
also requires P-256 key exchange in the absence of a different application profile.
-/

namespace Spec.TlsConn

open Spec.Tlsext

/-- The groups that the client can make a share in. -/
public def supportedGroups : List NamedGroup := [NamedGroup.X25519MLKEM768, NamedGroup.x25519]

/-- The signature schemes that the client checks: ECDSA with P-256 or P-384, RSA-PSS, Ed25519,
and RSA PKCS#1, which TLS 1.3 allows in certificates only. -/
public def supportedSignatureAlgorithms : List SignatureScheme :=
  [SignatureScheme.ecdsa_secp256r1_sha256, SignatureScheme.ecdsa_secp384r1_sha384,
    SignatureScheme.rsa_pss_rsae_sha256, SignatureScheme.rsa_pss_rsae_sha384,
    SignatureScheme.rsa_pss_rsae_sha512, SignatureScheme.ed25519,
    SignatureScheme.rsa_pkcs1_sha256, SignatureScheme.rsa_pkcs1_sha384,
    SignatureScheme.rsa_pkcs1_sha512]

/-- A supported client configuration. -/
public structure Config where
  /-- Groups advertised in the ClientHello, most preferred first. -/
  groups : List NamedGroup
  /-- Groups with a share in the first ClientHello. -/
  keyShareGroups : List NamedGroup
  /-- Signature schemes advertised in the ClientHello, most preferred first. -/
  signatureAlgorithms : List SignatureScheme
  /-- The trust anchors, each a certificate in DER (RFC 5937 §2). -/
  anchors : List (List UInt8)
  /-- The server's DNS name: the `server_name`, and the name its certificate must present. -/
  host : List UInt8
  /-- Some groups, each supported. -/
  groups_supported : groups ≠ [] ∧ groups ⊆ supportedGroups
  /-- Some key shares, of groups in `groups`, in the same order. -/
  keyShareGroups_sublist : keyShareGroups ≠ [] ∧ keyShareGroups.Sublist groups
  /-- Some signature schemes, each supported. -/
  signatureAlgorithms_supported :
    signatureAlgorithms ≠ [] ∧ signatureAlgorithms ⊆ supportedSignatureAlgorithms
  /-- Each trust anchor decodes. -/
  anchors_parse : ∀ a ∈ anchors, (Spec.X509.decode a).isSome
  /-- The DNS name has 1 to 255 bytes. -/
  -- Unspecified in RFC 6066 §3; OpenSSL's choice: at most 255 bytes.
  host_length : 1 ≤ host.length ∧ host.length ≤ 255

end Spec.TlsConn
