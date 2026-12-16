module

public import BinaryEcdsa
public import PublicKey
public import RsaVerify
public import Ecdsa

/-!
# Signatures under the key of a certificate

Sources:
- `pssSignatureValid`: [RFC 4055 §3.3](https://www.rfc-editor.org/rfc/rfc4055#section-3.3) for a key with parameters.
- `ecdsaHash?`: the ECDSA signature algorithms of [RFC 3279 §2.2.3](https://www.rfc-editor.org/rfc/rfc3279#section-2.2.3).
- `verifySignatureWith`, `verifySignature`: [RFC 5280 §4.1.1.2](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.1.2).
- `certificateSignedByWith`, `certificateSignedBy`: [RFC 5280 §4.1.1.3](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.1.3).
- `verifySignatureWith`, `verifySignature`: EdDSA ([RFC 8410 §6](https://www.rfc-editor.org/rfc/rfc8410#section-6)),
  ML-DSA ([RFC 9881 §3](https://www.rfc-editor.org/rfc/rfc9881#section-3)) and SLH-DSA
  ([RFC 9909 §4](https://www.rfc-editor.org/rfc/rfc9909#section-4)) with the empty context.
  SM2 with SM3 uses the default user identifier and the certificate format of
  [GB/T 20518-2018 §5.2.2](https://openstd.samr.gov.cn/bzgk/std/newGbInfo?hcno=F7B410A1B0C06206E5FFB0FBFEE82C75).
-/

namespace Spec.Keys

open Spec.Algorithms (SignatureAlgorithm)
open Spec.Asn1 (BitString)
open Spec.X509 (AlgorithmIdentifier SubjectPublicKeyInfo Certificate)
open Spec.Modarith (os2ip)

/-- RSASSA-PSS with the parameters of `algorithm`, which a key's parameters `restriction` restrict
to the same hash functions, which `keyMayRestrictTo`, and at least its salt length, of 0 or more. -/
def pssSignatureValid (algorithm : AlgorithmIdentifier) (n e : List UInt8)
    (restriction : Option PssParameters) (message signature : List UInt8) : Bool :=
  (pssParameters? algorithm.parameters).any fun p =>
    -- OpenSSL deviates from RFC 4055 §3.3: it does not compare the trailer fields.
    p.valid && restriction.all (fun r =>
        r.hash = p.hash ∧ r.mgfHash = p.mgfHash ∧ keyMayRestrictTo r.hash ∧ keyMayRestrictTo r.mgfHash ∧
          0 ≤ r.saltLength ∧ r.saltLength ≤ p.saltLength) &&
      -- OpenSSL deviates from RFC 4055 §2.2 and §3.1: for MGF1 and the message, it also accepts
      -- SHA-512/224, SHA-512/256, SHA-3, SM3, MD5 and RIPEMD-160.
      match p.hash.hashFunction?, p.mgfHash.hashFunction? with
      | some H, some G => Spec.RsaVerify.pssVerify H (os2ip n) (os2ip e) message signature
          p.saltLength.toNat G
      | _, _ => false

/-- The hash function of an ECDSA signature. -/
-- OpenSSL deviates from SEC 1 v2.0 Appendix C.5: it verifies `ecdsa-with-Recommended` and
-- `ecdsa-with-Specified` with SHA-256, ignores the hash function that the parameters of
-- `ecdsa-with-Specified` name, and takes the strength of the certificate's own key for them.
def ecdsaHash? : SignatureAlgorithm → Option Spec.HashFunction
  | .ecdsa d => some d.hashFunction
  | .ecdsaWithRecommended | .ecdsaWithSpecified => some (Spec.Sha2.hashFunction .sha256)
  | _ => none

/-- `algorithm` is a signature algorithm for the type of `key`. -/
public def signatureFitsKey (algorithm : AlgorithmIdentifier) (key : PublicKey) : Bool :=
  match SignatureAlgorithm.ofOid? algorithm.algorithm, key with
  | some (.rsaPkcs1 _), .rsa _ _ | some .rsaPss, .rsa _ _ | some .rsaPss, .rsaPss _ _ _
  | some .md2WithRSA, .rsa _ _ | some .md4WithRSA, .rsa _ _ | some .md5WithRSA, .rsa _ _
  | some .mdc2WithRSA, .rsa _ _ | some .ripemd160WithRSA, .rsa _ _ | some .md5WithRSAOiw, .rsa _ _
  | some .sha1WithRSAOiw, .rsa _ _ | some .shaWithRSAOiw, .rsa _ _ => true
  | some (.ecdsa _), .ec _ _ | some .ecdsaWithSHA1, .ec _ _ | some .ecdsaWithRecommended, .ec _ _
  | some .ecdsaWithSpecified, .ec _ _ => true
  | some (.ecdsa _), .ecBinary _ _ | some .ecdsaWithSHA1, .ecBinary _ _
  | some .ecdsaWithRecommended, .ecBinary _ _ | some .ecdsaWithSpecified, .ecBinary _ _ => true
  | some (.dsa _), .dsa _ | some .dsaWithSHA1Oiw, .dsa _ | some .dsaWithSHAOiw, .dsa _ => true
  | some .ed25519, .ed25519 _ | some .ed448, .ed448 _ | some .sm2WithSm3, .sm2 _ => true
  | some (.mlDsa P), .mlDsa Q _ | some (.slhDsa P), .slhDsa Q _ => P = Q
  | _, _ => false

/-- `algorithm` is a signature algorithm that `signatureFitsKey` fits to some type of key. -/
public def signatureAlgorithmKnown (algorithm : AlgorithmIdentifier) : Bool :=
  (SignatureAlgorithm.ofOid? algorithm.algorithm).isSome

/-- Verify the signature on `message` with `key`, dispatching on the
signature algorithm. -/
-- OpenSSL deviates from RFC 3279 §2.2.1 and §2.2.2, RFC 4055 §5, RFC 5758 §3.1 and §3.2,
-- RFC 8410 §3, RFC 9688 §3.1 and §3.2, RFC 9881 §3 and RFC 9909 §4: it ignores the parameters,
-- but those of RSASSA-PSS.
def verifySignatureWith {M : Type → Type} [Monad M] (verifyEcdsa : Spec.Ecdsa.Verifier M)
    (algorithm : AlgorithmIdentifier) (key : PublicKey)
    (message : List UInt8) (signature : BitString) : M Bool := do
  let s := signature.bytes
  if signature.unusedBits.val != 0 || !signatureFitsKey algorithm key then return false
  match SignatureAlgorithm.ofOid? algorithm.algorithm, key with
  | some (.rsaPkcs1 d), .rsa n e =>
    return Spec.RsaVerify.pkcs1Verify d (os2ip n) (os2ip e) message s == some true
  | some .rsaPss, .rsa n e => return pssSignatureValid algorithm n e none message s
  | some .rsaPss, .rsaPss n e restriction => return pssSignatureValid algorithm n e restriction message s
  | some a, .ec c q =>
    let some H := ecdsaHash? a | return false
    verifyEcdsa H c q s message
  | some a, .ecBinary c q => return (ecdsaHash? a).any fun H => Spec.EcBinary.verifyDer H c q s message
  | some .ed25519, .ed25519 A => return (vector? 64 s).any (Spec.Ed25519.signatureIsValid A message)
  | some .ed448, .ed448 A => return (vector? 114 s).any (Spec.Ed448.signatureIsValid A message)
  | some (.dsa d), .dsa k => return Spec.Dsa.verifyDer d.hashFunction k s message
  | some (.mlDsa P), .mlDsa _ pk => return Spec.Fips204.verify P pk message [] s
  | some (.slhDsa P), .slhDsa _ pk => return Spec.SlhDsa.verify P pk message [] s
  -- OpenSSL deviates from GB/T 20518-2018 §5.2.2: it ignores parameters in an SM2 certificate
  -- signature identifier. The standard specifies that the identifier has no parameters.
  | some .sm2WithSm3, .sm2 Q => return Spec.Sm2.verifyDer Spec.Sm2.defaultId Q s message
  -- `ecdsa-with-SHA1` and the legacy algorithms, which the client refuses as weak
  -- (`signatureWeak`) before verifying; and X25519 and X448, keys for key agreement (RFC 8410 §3).
  | _, _ => return false

/-- Verify a signature using the standard ECDSA calculation. -/
public def verifySignature (algorithm : AlgorithmIdentifier) (key : PublicKey)
    (message : List UInt8) (signature : BitString) : Bool :=
  verifySignatureWith (M := Id) Spec.Ecdsa.verifyDer algorithm key message signature

/-- Verify the signature on the original TBSCertificate octets with the issuer's key. -/
public def certificateSignedByWith {M : Type → Type} [Monad M] (verifyEcdsa : Spec.Ecdsa.Verifier M)
    (spki : SubjectPublicKeyInfo) (c : Certificate) : M Bool := do
  let some key := publicKey spki | return false
  verifySignatureWith verifyEcdsa c.signatureAlgorithm key c.tbsOctets c.signatureValue

/-- The signature on the certificate is valid under the issuer's public key. -/
public def certificateSignedBy (spki : SubjectPublicKeyInfo) (c : Certificate) : Bool :=
  certificateSignedByWith (M := Id) Spec.Ecdsa.verifyDer spki c

end Spec.Keys
