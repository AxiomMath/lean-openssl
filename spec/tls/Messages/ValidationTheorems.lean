module

public import tls.Messages.Validation
import X509Theorems
import CertChainTheorems
import all Asn1
import all Asn1Time
import all Block
import all Byte
import all Calendar
import all CeilDiv
import all CertChain
import all Extensions
import all PathBuilding
import all NameComparison
import all GeneralNames
import all Algorithms.Hashes
import all Algorithms.Signatures
import all Algorithms.Keys
import all PssParameters
import all PublicKey
import all Signature
import all EcParameters
import all CertMatch
import all Curve25519
import all EcCurve
import all PrimeCurves
import all Ecdsa
import all Ed25519
import all Endian
import all Hkdf
import all Hmac
import all IntegerEncoding
import all NameConstr
import all Resources
import all Notation
import all RsaVerify
import all Sha1
import all Sha2
import all tls.KeySchedule
import all tls.Messages.Extensions
import all tls.Messages.HelloChecks
import all tls.CertificatePolicy
import all tls.Messages.Validation
import all tls.Wire
import all tls.Wire.Presentation
import all X25519
import all X509
import all X509Theorems

/-!
# The TLS 1.3 client: theorems and examples for `Validation.lean`

Sources:
- Examples: §4.2.3, §4.5.2, [RFC 8448 §3](https://www.rfc-editor.org/rfc/rfc8448#section-3),
  [RFC 8032 §7.1](https://www.rfc-editor.org/rfc/rfc8032#section-7.1) and
  [RFC 5280 Appendix C.1](https://www.rfc-editor.org/rfc/rfc5280#appendix-C.1)
-/

namespace Spec.TlsClient

/-! ## Examples -/

open Spec.Notation
open Spec.Tlsext
open Presentation
open Spec.CertMatch (PresentedIdentifier checkServiceIdentity)

-- §4.2.3: the `random` of a HelloRetryRequest.
example :
    Spec.Sha2.sha256 "HelloRetryRequest".toUTF8.toList = helloRetryRequestRandom := by
  simp only [String.toUTF8_eq_toByteArray]; decide +kernel

-- §4.5.2: the content of a server signature when the transcript hash is 32 bytes of 01.
example : signedContent (List.replicate 32 0x01) =
      List.replicate 64 0x20 ++ "TLS 1.3, server CertificateVerify".toUTF8.toList ++ [0x00]
        ++ List.replicate 32 0x01 := by
  simp only [String.toUTF8_eq_toByteArray]; decide +kernel

-- RFC 8448 §3: the ServerHello answers the ClientHello. OpenSSL also accepts it with
-- `legacy_version` 0x0304, which RFC 9846 §4.2.3 rejects (see `checkServerHello`).
example :
    let clientHello : List UInt8 :=
      [0x01, 0x00, 0x00, 0xc0, 0x03, 0x03, 0xcb, 0x34, 0xec, 0xb1, 0xe7, 0x81, 0x63, 0xba, 0x1c,
      0x38, 0xc6, 0xda, 0xcb, 0x19, 0x6a, 0x6d, 0xff, 0xa2, 0x1a, 0x8d, 0x99, 0x12, 0xec, 0x18,
      0xa2, 0xef, 0x62, 0x83, 0x02, 0x4d, 0xec, 0xe7, 0x00, 0x00, 0x06, 0x13, 0x01, 0x13, 0x03,
      0x13, 0x02, 0x01, 0x00, 0x00, 0x91, 0x00, 0x00, 0x00, 0x0b, 0x00, 0x09, 0x00, 0x00, 0x06,
      0x73, 0x65, 0x72, 0x76, 0x65, 0x72, 0xff, 0x01, 0x00, 0x01, 0x00, 0x00, 0x0a, 0x00, 0x14,
      0x00, 0x12, 0x00, 0x1d, 0x00, 0x17, 0x00, 0x18, 0x00, 0x19, 0x01, 0x00, 0x01, 0x01, 0x01,
      0x02, 0x01, 0x03, 0x01, 0x04, 0x00, 0x23, 0x00, 0x00, 0x00, 0x33, 0x00, 0x26, 0x00, 0x24,
      0x00, 0x1d, 0x00, 0x20, 0x99, 0x38, 0x1d, 0xe5, 0x60, 0xe4, 0xbd, 0x43, 0xd2, 0x3d, 0x8e,
      0x43, 0x5a, 0x7d, 0xba, 0xfe, 0xb3, 0xc0, 0x6e, 0x51, 0xc1, 0x3c, 0xae, 0x4d, 0x54, 0x13,
      0x69, 0x1e, 0x52, 0x9a, 0xaf, 0x2c, 0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04, 0x00, 0x0d,
      0x00, 0x20, 0x00, 0x1e, 0x04, 0x03, 0x05, 0x03, 0x06, 0x03, 0x02, 0x03, 0x08, 0x04, 0x08,
      0x05, 0x08, 0x06, 0x04, 0x01, 0x05, 0x01, 0x06, 0x01, 0x02, 0x01, 0x04, 0x02, 0x05, 0x02,
      0x06, 0x02, 0x02, 0x02, 0x00, 0x2d, 0x00, 0x02, 0x01, 0x01, 0x00, 0x1c, 0x00, 0x02, 0x40,
      0x01]
    let serverHello : List UInt8 :=
      [0x02, 0x00, 0x00, 0x56, 0x03, 0x03, 0xa6, 0xaf, 0x06, 0xa4, 0x12, 0x18, 0x60, 0xdc, 0x5e,
      0x6e, 0x60, 0x24, 0x9c, 0xd3, 0x4c, 0x95, 0x93, 0x0c, 0x8a, 0xc5, 0xcb, 0x14, 0x34, 0xda,
      0xc1, 0x55, 0x77, 0x2e, 0xd3, 0xe2, 0x69, 0x28, 0x00, 0x13, 0x01, 0x00, 0x00, 0x2e, 0x00,
      0x33, 0x00, 0x24, 0x00, 0x1d, 0x00, 0x20, 0xc9, 0x82, 0x88, 0x76, 0x11, 0x20, 0x95, 0xfe,
      0x66, 0x76, 0x2b, 0xdb, 0xf7, 0xc6, 0x72, 0xe1, 0x56, 0xd6, 0xcc, 0x25, 0x3b, 0x83, 0x3d,
      0xf1, 0xdd, 0x69, 0xb1, 0xb0, 0x4e, 0x75, 0x1f, 0x0f, 0x00, 0x2b, 0x00, 0x02, 0x03, 0x04]
    ((clientHelloMessage clientHello).bind fun ch => (serverHelloOf serverHello).map fun sh =>
        (serverHelloIsValid ch none sh,
          serverHelloIsValid ch none { sh with legacy_version := ProtocolVersion.tls1_3 },
          (serverShare sh).map (·.group)))
      = some (true, true, some NamedGroup.x25519) := by
  decide +kernel

-- The client ignores unrecognized types in an EncryptedExtensions, but not in a ServerHello.
example :
    let empty (t : ExtensionType) : Extension := ⟨t, opaqueOf [] (by decide)⟩
    extensionsAnswer [] .encrypted_extensions [empty 0x1234, empty 0x1234]
      ∧ !extensionsAnswer [] .encrypted_extensions [empty 1]
      ∧ !extensionsAnswer [ExtensionType.server_name] .encrypted_extensions
        [empty ExtensionType.server_name, empty ExtensionType.server_name]
      ∧ !extensionsAnswer [] .server_hello [empty 0x1234]
      ∧ (Codec.decodeExact (α := opaque<1..2^16-1>) [0, 1, 7]).isSome
      ∧ (Codec.decodeExact (α := opaque<1..2^16-1>) [0, 0]).isNone := by
  decide +kernel

-- RFC 8032 §7.1 TEST 1: a scheme that does not fit the key, and a short signature.
example :
    let A : Vector UInt8 32 :=
      #v[0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07,
        0x3a, 0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07,
        0x51, 0x1a]
    let signature : List UInt8 :=
      [0xe5, 0x56, 0x43, 0x00, 0xc3, 0x60, 0xac, 0x72, 0x90, 0x86, 0xe2, 0xcc, 0x80, 0x6e, 0x82,
        0x8a, 0x84, 0x87, 0x7f, 0x1e, 0xb8, 0xe5, 0xd9, 0x74, 0xd8, 0x73, 0xe0, 0x65, 0x22, 0x49,
        0x01, 0x55, 0x5f, 0xb8, 0x82, 0x15, 0x90, 0xa3, 0x3b, 0xac, 0xc6, 0x1e, 0x39, 0x70, 0x1c,
        0xf9, 0xb4, 0x6b, 0xd2, 0x5b, 0xf5, 0xf0, 0x59, 0x5b, 0xbe, 0x24, 0x65, 0x51, 0x41, 0x43,
        0x8e, 0x7a, 0x10, 0x0b]
    verifySignature (.ed25519 A) SignatureScheme.ecdsa_secp256r1_sha256 [] signature = false
      ∧ verifySignature (.ed25519 A) SignatureScheme.ed25519 [] (signature.take 63) = false := by
  decide +kernel

-- RFC 5280 Appendix C.1 as its own trust anchor: a valid path, but no `subjectAltName` and a
-- 1024-bit key.
example :
    (Spec.X509.decode Spec.X509.appendixC1).map (fun c =>
      (Spec.CertChain.validatePath Spec.CertChain.noDraws (fun _ _ => true) (fun _ => none)
          ⟨2004, 5, 1, 0, 0, 0⟩ [c] == some none,
        presentedIdentifiers c,
        match serverCertificatePath Spec.CertChain.noDraws [c] [] c ⟨2004, 5, 1, 0, 0, 0⟩
            (.dnsId "example.com".toUTF8.toList) with
        | some (.error failure) => some failure
        | _ => none,
        keyStrongEnough c.tbsCertificate.subjectPublicKeyInfo))
      = some (true, [], some .weak, false) := by
  decide +kernel

-- Certificates with one entry and with none, and two that are refused.
example :
    (Codec.decodeExact (α := Certificate) [0, 0, 0, 6, 0, 0, 1, 0x30, 0, 0]).map
      (fun c => (c.certificate_request_context.items,
        c.certificate_list.items.map (·.cert_data.items)))
      = some ([], [[0x30]])
    ∧ (Codec.decodeExact (α := Certificate) [0, 0, 0, 0]).map (·.certificate_list.items.length)
      = some 0
    ∧ Codec.decodeExact (α := Certificate) [0, 0, 0, 5, 0, 0, 0, 0, 0] = none
    ∧ Codec.decodeExact (α := Certificate) [0, 0, 0, 8, 0, 0, 1, 0x30, 0, 2, 0xff, 0xff] = none := by
  decide +kernel

-- A CertificateVerify with `ed25519` and a two-byte signature; one byte more is refused.
example :
    (Codec.decodeExact (α := CertificateVerify) [0x08, 0x07, 0, 2, 0xaa, 0xbb]).map
      (fun cv => (cv.algorithm, cv.signature.items)) = some (SignatureScheme.ed25519, [0xaa, 0xbb])
    ∧ Codec.decodeExact (α := CertificateVerify) [0x08, 0x07, 0, 2, 0xaa, 0xbb, 0xcc] = none := by
  decide +kernel

-- A `subjectAltName` with a `dNSName` and an `rfc822Name`.
example :
    let san : Spec.X509.Extension := ⟨Spec.X509.idCeSubjectAltName, false,
      [0x30, 0x13, 0x82, 0x0b] ++ "example.com".toUTF8.toList ++ [0x81, 0x04] ++ "a@b.".toUTF8.toList⟩
    let c : Spec.X509.Certificate :=
      { Spec.X509.tinyCertificate with tbsCertificate :=
          { Spec.X509.tinyTbs with extensions := some [san] } }
    presentedIdentifiers c = [⟨.dnsId, "example.com".toUTF8.toList⟩, ⟨.other, "a@b.".toUTF8.toList⟩]
      ∧ checkServiceIdentity (presentedIdentifiers c) (.dnsId "example.com".toUTF8.toList) := by
  decide +kernel

-- Certificates whose extensions do and do not allow a TLS server.
example :
    let withExtension (e : Spec.X509.Extension) : Spec.X509.Certificate :=
      { Spec.X509.tinyCertificate with tbsCertificate :=
          { Spec.X509.tinyTbs with extensions := some [e] } }
    let keyUsage (unusedBits bits : UInt8) : Spec.X509.Extension :=
      ⟨Spec.CertChain.ExtensionId.keyUsage.oid, true, [0x03, 0x02, unusedBits, bits]⟩
    let extKeyUsage (purpose : List Nat) : Spec.X509.Extension :=
      ⟨Spec.X509.idCeExtKeyUsage, false,
        (Spec.Asn1.Tlv.sequence [Spec.Asn1.oidTlv purpose]).encode⟩
    let certType (unusedBits bits : UInt8) : Spec.X509.Extension :=
      ⟨Spec.CertChain.ExtensionId.netscapeCertType.oid, false, [0x03, 0x02, unusedBits, bits]⟩
    [serverUsageIsValid Spec.X509.tinyCertificate,
      serverUsageIsValid (withExtension (keyUsage 5 0xa0)),
      serverUsageIsValid (withExtension (keyUsage 2 0x04)),
      serverUsageIsValid (withExtension (keyUsage 5 0x20)),
      serverUsageIsValid (withExtension (extKeyUsage Spec.X509.idKpServerAuth)),
      serverUsageIsValid (withExtension (extKeyUsage [2, 5, 29, 37, 0])),
      serverUsageIsValid (withExtension (extKeyUsage [1, 3, 6, 1, 5, 5, 7, 3, 2])),
      serverUsageIsValid (withExtension (extKeyUsage nsSgc)),
      serverUsageIsValid (withExtension (certType 6 0x40)),
      serverUsageIsValid (withExtension (certType 7 0x80))] =
      [true, true, false, true, true, false, false, true, true, false] := by
  decide +kernel

end Spec.TlsClient
