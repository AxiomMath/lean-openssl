module

public import CertChain
public import CertMatch

/-!
# TLS server certificate policy

Sources: [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846)
- `presentedIdentifiers`: [RFC 9525 §1.5](https://www.rfc-editor.org/rfc/rfc9525#section-1.5)
  and [RFC 5280 §4.2.1.6](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.6).
- `serverPurposeAllowed`, `serverUsageIsValid`: [§4.5.1.2](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.1.2)
  and [RFC 5280 §4.2.1.12](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.12).
- `keyStrongEnough`: [Appendix C.2](https://www.rfc-editor.org/rfc/rfc9846#appendix-C.2),
  [SP 800-56B Rev. 2 Appendix D](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-56Br2.pdf#page=127) for RSA,
  and [SP 800-57 Part 1 Rev. 5 Table 2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-57pt1r5.pdf#page=66) for DSA and EC.
- `weakSignature`, `signatureWeak`: [§4.5.1.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.1.3).
- `serverPurpose`: [RFC 5280 §6.2](https://www.rfc-editor.org/rfc/rfc5280#section-6.2).
- `clientChecks`, `serverCertificatePath`: [RFC 5280 §6.1](https://www.rfc-editor.org/rfc/rfc5280#section-6.1) for the path,
  [RFC 9525 §6](https://www.rfc-editor.org/rfc/rfc9525#section-6) for service identity.
-/

namespace Spec.TlsClient

open Spec.CertMatch (PresentedIdentifier checkServiceIdentity)

/-- The DNS-IDs and IP-IDs in the certificate's subject alternative names. Other forms never match. -/
public def presentedIdentifiers (c : Spec.X509.Certificate) : List PresentedIdentifier :=
  match Spec.X509.extensionValue? (c.tbsCertificate.extensions.getD [])
      Spec.X509.idCeSubjectAltName with
  | some v =>
    ((Spec.CertChain.subjectAltName? v).getD []).map fun g =>
      if g.form = .dns then ⟨.dnsId, g.value⟩
      else if g.form = .ip then ⟨.ipId, g.value⟩
      else ⟨.other, g.value⟩
  | none => []

-- Legacy Server Gated Cryptography purposes from Netscape and Microsoft.
def nsSgc : List Nat := [2, 16, 840, 1, 113730, 4, 1]
def msSgc : List Nat := [1, 3, 6, 1, 4, 1, 311, 10, 3, 3]

/-- An extended key usage, if present, must permit server authentication or SGC. -/
def serverPurposeAllowed (c : Spec.X509.Certificate) : Bool :=
  (Spec.X509.extensionValue? (c.tbsCertificate.extensions.getD []) Spec.X509.idCeExtKeyUsage).all
    fun v => (Spec.X509.keyPurposes? v).any fun purposes =>
      -- OpenSSL deviates from RFC 5280 §4.2.1.12: a leaf whose purposes are only SGC is used to
      -- authenticate a server, a purpose it does not list.
      -- Unspecified in RFC 5280 §4.2.1.12 for a CA certificate; OpenSSL's choice: the same rule.
      purposes.any [Spec.X509.idKpServerAuth, nsSgc, msSgc].contains

/-- The certificate allows its key to authenticate a TLS server. -/
public def serverUsageIsValid (c : Spec.X509.Certificate) : Bool :=
  let value := Spec.X509.extensionValue? (c.tbsCertificate.extensions.getD [])
  (value Spec.CertChain.ExtensionId.keyUsage.oid).all (fun v =>
    (Spec.CertChain.keyUsage? v).any fun bits =>
      -- OpenSSL deviates from RFC 9846 §4.5.1.2: it also accepts keyEncipherment or keyAgreement
      -- without digitalSignature.
      [Spec.CertChain.KeyUsage.digitalSignature, .keyEncipherment, .keyAgreement].any
        (Spec.CertChain.bitAt bits ·.bit)) &&
    serverPurposeAllowed c &&
    -- Unspecified in RFC 5280 §4.2; OpenSSL's choice.
    (value Spec.CertChain.ExtensionId.netscapeCertType.oid).all fun v =>
      (Spec.CertChain.keyUsage? v).any fun bits =>
        Spec.CertChain.bitAt bits Spec.CertChain.NetscapeCertType.sslServer.bit

/-- A decodable public key with at least 112 bits of estimated security. -/
def keyStrongEnough (spki : Spec.X509.SubjectPublicKeyInfo) : Bool :=
  match Spec.Keys.publicKey spki with
  -- Unspecified in RFC 9846 Appendix C.2; OpenSSL rounds RSA strength to the nearest eight bits.
  | some (.rsa n _) | some (.rsaPss n _ _) => 2 ^ 1962 ≤ Spec.Modarith.os2ip n
  | some (.dsa k) => 2048 ≤ Spec.Modarith.bits k.p && 224 ≤ Spec.Modarith.bits k.q
  -- Unspecified in RFC 9846 Appendix C.2; OpenSSL gives the point at infinity zero strength.
  | some (.ec c q) => q != .zero && 224 ≤ Spec.Modarith.bits c.n
  | some (.ecBinary c q) => q != .zero && 224 ≤ Spec.Modarith.bits c.n
  | some (.sm2 .zero) => false
  | some _ => true
  | none => false

/-- RFC 9846 §4.5.1.3 requires rejecting MD5 and recommends rejecting SHA-1. -/
-- Unspecified in RFC 9846 §4.5.1.3; OpenSSL's choice: it also rejects other legacy hashes and
-- requires 112 bits of hash security for RSASSA-PSS.
def weakSignature (algorithm : Spec.X509.AlgorithmIdentifier) : Bool :=
  match Spec.Algorithms.SignatureAlgorithm.ofOid? algorithm.algorithm with
  | some (.rsaPkcs1 .sha1) | some .ecdsaWithSHA1 | some (.dsa .sha1) | some .md2WithRSA
  | some .md4WithRSA | some .md5WithRSA | some .mdc2WithRSA | some .ripemd160WithRSA
  | some .md5WithRSAOiw | some .sha1WithRSAOiw | some .shaWithRSAOiw | some .dsaWithSHA1Oiw
  | some .dsaWithSHAOiw => true
  | some .rsaPss =>
      (Spec.Keys.pssParameters? algorithm.parameters).any fun p =>
        -- Unspecified in RFC 9846 §4.5.1.3; OpenSSL uses the subject key's strength for unusable
        -- PSS parameters. In this build, ASN1_INTEGER_get reads the salt length as a signed 32-bit long.
        p.valid && p.saltLength < 2 ^ 31 && p.hash.securityBits < 112
  | _ => false

/-- Whether the client rejects the certificate signature as weak. -/
-- Unspecified in RFC 9846 §4.5.1.3; OpenSSL rejects unknown algorithms and uses the subject
-- key's strength for `ecdsa-with-Recommended` and `ecdsa-with-Specified`.
def signatureWeak (c : Spec.X509.Certificate) : Bool :=
  weakSignature c.signatureAlgorithm || !Spec.Keys.signatureAlgorithmKnown c.signatureAlgorithm ||
    (Spec.Algorithms.SignatureAlgorithm.ofOid? c.signatureAlgorithm.algorithm matches
      some .ecdsaWithRecommended | some .ecdsaWithSpecified) &&
      !keyStrongEnough c.tbsCertificate.subjectPublicKeyInfo

/-- Whether a leaf or CA certificate permits TLS server authentication. -/
-- Unspecified in RFC 5280 §6.2; OpenSSL's choice: its server-purpose policy also applies to CAs.
def serverPurpose (nonLeaf : Bool) (c : Spec.X509.Certificate) : Bool :=
  if nonLeaf then serverPurposeAllowed c && Spec.CertChain.caForm c != some (.netscape false)
  else serverUsageIsValid c

/-- Check the chain's strength, then the leaf's service identity. -/
def clientChecks (reference : Spec.CertMatch.ReferenceIdentifier)
    (chain : List Spec.X509.Certificate) : Option Spec.CertChain.Failure :=
  -- Unspecified in RFC 9846 §4.5.1.2, which permits any trust-anchor signature and unadvertised
  -- fallback signatures; OpenSSL's choice: it accepts the certificate signatures it knows at the
  -- configured security level. The leaf key was checked before path building.
  if chain.zipIdx.any fun (c, i) =>
      0 < i && !keyStrongEnough c.tbsCertificate.subjectPublicKeyInfo ||
      i + 1 < chain.length && signatureWeak c then some .weak
  else if chain.head?.all fun c => checkServiceIdentity (presentedIdentifiers c) reference then none
  else some .identity

/-- Build and validate the server's certificate path, returning the chain or its first failure. -/
public def serverCertificatePath {M : Type → Type} [Monad M] (draws : Spec.CertChain.Draws M)
    (anchors sent : List Spec.X509.Certificate) (endEntity : Spec.X509.Certificate)
    (now : Spec.Calendar.DateTime) (reference : Spec.CertMatch.ReferenceIdentifier) :
    M (Except Spec.CertChain.Failure (List Spec.X509.Certificate)) :=
  -- OpenSSL also decodes ML-KEM, DH and DHX keys, which `keyStrongEnough` cannot read. For such a
  -- leaf of enough strength, OpenSSL validates the path first: it sends the alert of the path's
  -- first failure (unknown_ca without a trusted issuer), or for a valid path illegal_parameter, as
  -- the key cannot sign. Here the leaf gets bad_certificate.
  if !keyStrongEnough endEntity.tbsCertificate.subjectPublicKeyInfo then pure (.error .weak)
  else do
    let (path, publicDraws) := Spec.CertChain.buildPathWithDraws now anchors sent endEntity
    for _ in List.range publicDraws do
      let some _ ← draws.pub 16 | draws.loops
    match path with
    | none => return .error .noIssuer
    | some chain =>
      match ← Spec.CertChain.validatePath draws serverPurpose (clientChecks reference) now chain with
      | some failure => return .error failure
      | none => return .ok chain

end Spec.TlsClient
