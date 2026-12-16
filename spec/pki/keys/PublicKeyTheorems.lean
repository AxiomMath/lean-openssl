module

public import Signature
import all Signature
import all PublicKey
import all EcParameters
import all Algorithms.Hashes
import all Algorithms.Signatures
import all Algorithms.Keys
import all PssParameters
import X509Theorems
import all X509Theorems
import all X509
import all Asn1
import all Ber
import all MlDsa
import all Dsa
import all SlhDsa
import all EcCurve
import all PrimeCurves
import all Ecdsa
import all RsaVerify
import all IntegerEncoding
import all Endian
import all Block
import all Notation
import all CeilDiv
import all Sha1
import all Sha2

/-!
# The public key of a certificate: examples for `PssParameters.lean`, `PublicKey.lean` and `Signature.lean`

Sources:
- Examples: [RFC 5280 Appendix C.1](https://www.rfc-editor.org/rfc/rfc5280#appendix-C.1), and
  the `RSASSA-PSS-params` of [RFC 4055 §3.1](https://www.rfc-editor.org/rfc/rfc4055#section-3.1)
-/

namespace Spec.Keys

open Spec.X509 (SubjectPublicKeyInfo OpenValue)

/-! ## Examples -/

-- Appendix C.1: a 1024-bit RSA key with the exponent 65537, and a certificate signed with
-- sha1WithRSAEncryption by that key.
example :
    (Spec.X509.decode Spec.X509.appendixC1).map (fun c =>
      (match publicKey c.tbsCertificate.subjectPublicKeyInfo with
       | some (.rsa n e) => (n.length, e)
       | _ => (0, []),
       certificateSignedBy c.tbsCertificate.subjectPublicKeyInfo c)) =
      some ((128, [0x01, 0x00, 0x01]), true) := by
  decide +kernel

-- OpenSSL ignores the parameters; it reads a modulus with leading zero octets and the value 0, but
-- not a negative or empty INTEGER; and it reads the key as BER, with octets after it.
example :
    (Spec.X509.decode Spec.X509.appendixC1).map (fun c =>
      let spki := c.tbsCertificate.subjectPublicKeyInfo
      [certificateSignedBy spki { c with signatureValue := ⟨1, c.signatureValue.bytes⟩ },
        certificateSignedBy spki { c with signatureAlgorithm := ⟨[1, 2, 840, 10045, 4, 3, 2], none⟩ },
        certificateSignedBy spki { c with signatureAlgorithm := ⟨[1, 2, 840, 113549, 1, 1, 5], none⟩ },
        (publicKey { spki with algorithm := ⟨[1, 2, 840, 113549, 1, 1, 1], none⟩ }).isSome]) =
      some [false, false, true, true] ∧
    (match rsaPublicKey [0x30, 0x08, 0x02, 0x03, 0x00, 0x00, 0x81, 0x02, 0x01, 0x03],
        rsaPublicKey [0x30, 0x06, 0x02, 0x01, 0x00, 0x02, 0x01, 0x00] with
     | some (.rsa n e), some (.rsa n' e') => (n, e, n', e')
     | _, _ => ([], [], [1], [1])) = ([0x81], [0x03], [], []) ∧
    (rsaPublicKey [0x30, 0x06, 0x02, 0x01, 0x81, 0x02, 0x01, 0x03]).isNone ∧
    (rsaPublicKey [0x30, 0x05, 0x02, 0x00, 0x02, 0x01, 0x03]).isNone ∧
    [rsaPublicKey [0x30, 0x06, 0x02, 0x01, 0x05, 0x02, 0x01, 0x03, 0x00],
        rsaPublicKey [0x30, 0x81, 0x06, 0x02, 0x01, 0x05, 0x02, 0x01, 0x03],
        rsaPublicKey [0x30, 0x80, 0x02, 0x01, 0x05, 0x02, 0x01, 0x03, 0x00, 0x00]].map
      (fun | some (.rsa n e) => (n, e) | _ => ([], [])) = List.replicate 3 ([0x05], [0x03]) := by
  decide +kernel

-- An `id-Ed25519` key decodes when it has no parameters and 32 octets, and OpenSSL's key decoders
-- read it; unused bits are read as 0.
example :
    let spki (parameters : Option OpenValue) (unusedBits : Fin 8) (length : Nat) : SubjectPublicKeyInfo :=
      ⟨⟨[1, 3, 101, 112], parameters⟩, ⟨unusedBits, List.replicate length 0xFF⟩, true, true⟩
    (publicKey (spki none 0 32)).isSome ∧ (publicKey (spki (some (.primitive Spec.Asn1.tagNull [])) 0 32)).isNone
      ∧ (match publicKey (spki none 1 32) with
         | some (.ed25519 A) => A.toList.getLast? == some 0xFE
         | _ => false) = true
      ∧ (publicKey (spki none 0 31)).isNone
      ∧ (publicKey { spki none 0 32 with keyDecodable := false }).isNone := by
  decide +kernel

-- An ML-DSA-44 key decodes only from its DER encoding as received, without unused bits.
example :
    let spki (der : Bool) (unusedBits : Fin 8) : SubjectPublicKeyInfo :=
      ⟨⟨[2, 16, 840, 1, 101, 3, 4, 3, 17], none⟩, ⟨unusedBits, List.replicate 1312 0⟩, der, true⟩
    (publicKey (spki true 0)).isSome ∧ (publicKey (spki false 0)).isNone ∧
      (publicKey (spki true 1)).isNone := by
  decide +kernel

-- `RSASSA-PSS-params`: the DEFAULTs, the parameters of SHA-256 with a 32-octet salt, and a
-- trailer field that is not 1, which a key may have but not a signature.
example :
    let params (bs : List UInt8) : Option PssParameters := pssParameters? (some (.encoded bs))
    params [0x30, 0x00] = some ⟨.digest .sha1, .digest .sha1, 20, 1⟩ ∧
      params [0x30, 0x34, 0xa0, 0x0f, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03,
        0x04, 0x02, 0x01, 0x05, 0x00, 0xa1, 0x1c, 0x30, 0x1a, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86,
        0xf7, 0x0d, 0x01, 0x01, 0x08, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03,
        0x04, 0x02, 0x01, 0x05, 0x00, 0xa2, 0x03, 0x02, 0x01, 0x20] =
        some ⟨.digest .sha256, .digest .sha256, 32, 1⟩ ∧
      (params [0x30, 0x05, 0xa3, 0x03, 0x02, 0x01, 0x02]).map PssParameters.valid = some false ∧
      -- the hash function's parameters are not read: a BIT STRING of 9 unused bits in them
      params [0x30, 0x15, 0xa0, 0x13, 0x30, 0x11, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03,
        0x04, 0x02, 0x01, 0x30, 0x04, 0x03, 0x02, 0x09, 0x00] =
        some ⟨.digest .sha256, .digest .sha1, 20, 1⟩ ∧
      pssParameters? none = none := by
  decide +kernel

end Spec.Keys
