module

public import tls.Messages.HelloChecks
public import tls.CertificatePolicy
public import tls.KeySchedule
public import Sha2
public import RsaVerify
public import Ecdsa
public import Ed25519
import all tls.Wire.Presentation
import all Init.Data.String.Defs

/-!
# Certificate, CertificateVerify and Finished

Sources: [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846)
- Section `Certificate`:
  [§4.5.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.1) (the `X509` case of the
  `select`) and [§4.5.1.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.1.3)
- `rsaPssRsaeSchemes`, `ecdsaSchemes`, `verifySignatureWith`, `verifySignature`:
  [§4.3.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.3) (the meaning of each code point;
  for the brainpool schemes, [RFC 8734 §4](https://www.rfc-editor.org/rfc/rfc8734#section-4))
  and [§4.5.2](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.2) (the algorithm fits the key
  of the end-entity certificate)
- Section `CertificateVerify`: §4.5.2
- `finishedIsValid`: [§4.5.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.3)
-/

namespace Spec.TlsClient

open Spec.Notation Spec.Tlsext
open Presentation

/-! ## Certificate -/

public structure CertificateEntry where
  cert_data : opaque<1..2^24-1>
  extensions : Extension<0..2^16-1>
  deriving @[expose] DecidableEq

public instance : Codec CertificateEntry :=
  Codec.ofFields (fun e => (e.cert_data, e.extensions)) (fun p => ⟨p.1, p.2⟩)

public structure Certificate where
  certificate_request_context : opaque<0..2^8-1>
  certificate_list : CertificateEntry<0..2^24-1>
  deriving @[expose] DecidableEq

public instance : Codec Certificate :=
  Codec.ofFields (fun c => (c.certificate_request_context, c.certificate_list))
    (fun p => ⟨p.1, p.2⟩)

/-! ## The signature schemes -/

public def rsaPssRsaeSchemes : List (SignatureScheme × Spec.Sha2.Variant) :=
  [(SignatureScheme.rsa_pss_rsae_sha256, .sha256), (SignatureScheme.rsa_pss_rsae_sha384, .sha384),
    (SignatureScheme.rsa_pss_rsae_sha512, .sha512)]

public def ecdsaSchemes : List (SignatureScheme × Spec.Ecdsa.Curve × Spec.Sha2.Variant) :=
  [(SignatureScheme.ecdsa_secp256r1_sha256, Spec.Ecdsa.p256, .sha256),
    (SignatureScheme.ecdsa_secp384r1_sha384, Spec.Ecdsa.p384, .sha384),
    (SignatureScheme.ecdsa_secp521r1_sha512, Spec.Ecdsa.p521, .sha512),
    (SignatureScheme.ecdsa_brainpoolP256r1tls13_sha256, Spec.Ecdsa.brainpoolP256r1, .sha256),
    (SignatureScheme.ecdsa_brainpoolP384r1tls13_sha384, Spec.Ecdsa.brainpoolP384r1, .sha384),
    (SignatureScheme.ecdsa_brainpoolP512r1tls13_sha512, Spec.Ecdsa.brainpoolP512r1, .sha512)]

/-- Whether `signature` is a signature of `content` under `key` with the algorithm `scheme`. -/
def verifySignatureWith {M : Type → Type} [Monad M] (verifyEcdsa : Spec.Ecdsa.Verifier M)
    (key : Spec.Keys.PublicKey) (scheme : SignatureScheme)
    (content signature : List UInt8) : M Bool := do
  match key with
  | .rsa n e =>
    match rsaPssRsaeSchemes.lookup scheme with
    | some digest =>
      let H := Spec.Sha2.hashFunction digest
      return Spec.RsaVerify.pssVerify H (Spec.Modarith.os2ip n) (Spec.Modarith.os2ip e) content signature
        H.L
    | none => return false
  | .ec c q =>
    match ecdsaSchemes.lookup scheme with
    | some (curve, digest) =>
      if c != curve then return false
      verifyEcdsa (Spec.Sha2.hashFunction digest) c q signature content
    | none => return false
  | .ed25519 A =>
    return scheme == SignatureScheme.ed25519 &&
      if h : signature.length = 64 then
        Spec.Ed25519.signatureIsValid A content ⟨signature.toArray, by simpa using h⟩
      else false
  -- The `rsa_pss_pss` schemes of an `id-RSASSA-PSS` key, which the client does not offer.
  | .rsaPss _ _ _ => return false
  -- `ed448`, `sm2sig_sm3`, `mldsa` and `slhdsa` schemes, which the client does not offer; and DSA,
  -- the binary curves, X25519 and X448, which TLS 1.3 has no scheme for.
  | .ed448 _ | .sm2 _ | .mlDsa _ _ | .slhDsa _ _ | .dsa _ | .ecBinary _ _ | .x25519 _ | .x448 _ =>
    return false

/-- Verify a handshake signature using the standard ECDSA calculation. -/
public def verifySignature (key : Spec.Keys.PublicKey) (scheme : SignatureScheme)
    (content signature : List UInt8) : Bool :=
  verifySignatureWith (M := Id) Spec.Ecdsa.verifyDer key scheme content signature

/-! ## CertificateVerify -/

public structure CertificateVerify where
  algorithm : SignatureScheme
  signature : opaque<0..2^16-1>
  deriving @[expose] DecidableEq

public instance : Codec CertificateVerify :=
  Codec.ofFields (fun c => (c.algorithm, c.signature)) (fun p => ⟨p.1, p.2⟩)

def serverContextString : List UInt8 := "TLS 1.3, server CertificateVerify".toUTF8.toList

/-- What a server's CertificateVerify signs; `content` is
`Transcript-Hash(Handshake Context, Certificate)`. -/
public def signedContent (content : List UInt8) : List UInt8 :=
  List.replicate 64 0x20 ‖ serverContextString ‖ [0x00] ‖ content

/-- Verify the server's signature on the context-bound transcript hash using an offered scheme. -/
public def certificateVerifyIsValidWith {M : Type → Type} [Monad M] (verifyEcdsa : Spec.Ecdsa.Verifier M)
    (offered : List SignatureScheme) (key : Spec.Keys.PublicKey)
    (transcriptHash : List UInt8) (cv : CertificateVerify) : M Bool := do
  if !offered.contains cv.algorithm then return false
  verifySignatureWith verifyEcdsa key cv.algorithm (signedContent transcriptHash) cv.signature.items

/-- The server used an offered scheme and signed the handshake transcript. -/
public def certificateVerifyIsValid (offered : List SignatureScheme) (key : Spec.Keys.PublicKey)
    (transcriptHash : List UInt8) (cv : CertificateVerify) : Bool :=
  certificateVerifyIsValidWith (M := Id) Spec.Ecdsa.verifyDer offered key transcriptHash cv

/-! ## Finished -/

public def finishedIsValid (s : Spec.Tls13.Suite) (baseKey : s.hash.Digest)
    (messages verifyData : List UInt8) : Bool :=
  verifyData == (Spec.Tls13.verifyData s baseKey messages).toList

end Spec.TlsClient
