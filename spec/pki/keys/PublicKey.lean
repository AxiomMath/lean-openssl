module

public import Algorithms.Keys
public import PssParameters
public import EcParameters
public import Ed25519
public import Ed448
public import Dsa
import all X509

/-!
# The public key of a certificate

Sources: the `subjectPublicKey` of
[RFC 5280 §4.1.2.7](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.7), by its algorithm
(spec/algorithms):
- `rsaPublicKey`: [RFC 3279 §2.3.1](https://www.rfc-editor.org/rfc/rfc3279#section-2.3.1), with
  the `RSAPublicKey` of [RFC 8017 Appendix A.1.1](https://www.rfc-editor.org/rfc/rfc8017#appendix-A.1.1)
- `rsaPssPublicKey`: the key of
  [RFC 4055 §1.2](https://www.rfc-editor.org/rfc/rfc4055#section-1.2) and
  [§3.1](https://www.rfc-editor.org/rfc/rfc4055#section-3.1), with the parameter rules of
  [RFC 5756 §§2–4](https://www.rfc-editor.org/rfc/rfc5756#section-2) for PSS and OAEP keys
- `ecPublicKey`: the `ECPoint` of
  [RFC 5480 §2.2](https://www.rfc-editor.org/rfc/rfc5480#section-2.2) on the curve of its parameters (`EcParameters.lean`)
- `publicKey`: Ed25519, Ed448, X25519 and X448: their keys of 32, 57, 32 and 56 octets, without parameters
  ([RFC 8410 §3](https://www.rfc-editor.org/rfc/rfc8410#section-3) and
  [§4](https://www.rfc-editor.org/rfc/rfc8410#section-4))
- `publicKey`: the DSA key in [RFC 3279 §2.3.2](https://www.rfc-editor.org/rfc/rfc3279#section-2.3.2)
  (spec/signature/dsa)
- `publicKey`: ML-DSA: [RFC 9881 §4](https://www.rfc-editor.org/rfc/rfc9881#section-4); SLH-DSA:
  [RFC 9909 §5](https://www.rfc-editor.org/rfc/rfc9909#section-5)
-/

namespace Spec.Keys

open Spec.Algorithms (HashAlgorithm KeyAlgorithm)
open Spec.Asn1 (Tlv BitString tagInt primitive? readBer berSequence?)
open Spec.X509 (OpenValue SubjectPublicKeyInfo)

/-- `rsa`: the modulus and the public exponent, as octets without leading zero octets. `rsaPss`:
the same, for RSASSA-PSS only, with the parameters that its signatures must have. -/
public inductive PublicKey where
  | rsa (modulus publicExponent : List UInt8)
  | rsaPss (modulus publicExponent : List UInt8) (parameters : Option PssParameters)
  | ec (curve : Spec.Ecdsa.Curve) (point : Spec.Ecdsa.Point curve)
  | ecBinary (curve : Spec.EcBinary.BinaryCurve) (point : Spec.EcBinary.Point curve)
  | ed25519 (A : Vector UInt8 32)
  | ed448 (A : Vector UInt8 57)
  | x25519 (key : Vector UInt8 32)
  | x448 (key : Vector UInt8 56)
  | sm2 (point : Spec.Ecdsa.Point Spec.Sm2.sm2Curve)
  | mlDsa (parameterSet : Spec.Fips204.ParameterSet) (key : List UInt8)
  | dsa (key : Spec.Dsa.PublicKey)
  | slhDsa (parameterSet : Spec.SlhDsa.ParameterSet) (key : List UInt8)

/-- A non-negative INTEGER, as octets without leading zero octets. -/
def nonNegativeInteger? (t : Tlv) : Option (List UInt8) :=
  match primitive? tagInt t with
  -- OpenSSL deviates from X.690 §8.3.2: it accepts leading zero octets; and from RFC 8017 §3.1:
  -- it accepts the value 0.
  | some (x :: rest) => if x < 0x80 then some ((x :: rest).dropWhile (· == 0)) else none
  | _ => none

-- OpenSSL deviates from RFC 8017 Appendix A.1.1 and RFC 5280 §4.1 (DER): it reads the
-- `RSAPublicKey` as BER, and ignores the octets after it.
def rsaPublicKey (bytes : List UInt8) : Option PublicKey :=
  match (readBer bytes).bind (berSequence? ·.1) with
  | some [(n, _), (e, _)] =>
    match nonNegativeInteger? n, nonNegativeInteger? e with
    | some modulus, some publicExponent => some (.rsa modulus publicExponent)
    | _, _ => none
  | _ => none

/-- An `id-RSASSA-PSS` key: without parameters, or with parameters that its signatures must
have. -/
-- OpenSSL deviates from RFC 4055 §3.1 (the trailer field MUST be 1): it does not check the
-- trailer field of a key, and takes a key with a negative salt length, whose signatures fail.
def rsaPssPublicKey (parameters : Option OpenValue) (bytes : List UInt8) : Option PublicKey :=
  match rsaPublicKey bytes, parameters with
  | some (.rsa n e), none => some (.rsaPss n e none)
  | some (.rsa n e), some _ => (pssParameters? parameters).map (.rsaPss n e ∘ some)
  | _, _ => none

/-- An `id-ecPublicKey` key on a named prime or binary curve, or on the SM2 curve. -/
def ecPublicKey (parameters : Option OpenValue) (bytes : List UInt8) : Option PublicKey :=
  if sm2Parameters parameters then (Spec.Ecdsa.decodePoint Spec.Sm2.sm2Curve bytes).map .sm2
  else match primeCurve? parameters, binaryCurve? parameters with
    | some c, _ => (Spec.Ecdsa.decodePoint c bytes).map (.ec c)
    | none, some c => (Spec.EcBinary.decodePublicKey c bytes).map (.ecBinary c)
    | none, none => none

/-- The octets of a BIT STRING, with its unused bits set to 0. -/
-- OpenSSL deviates from RFC 3279 §2.3.1, RFC 5480 §2.2 and RFC 8410 §4: it accepts a key with
-- unused bits, and reads it from these octets.
def keyOctets (b : BitString) : List UInt8 :=
  b.bytes.dropLast ++ (b.bytes.getLast?.map (· &&& (0xFF <<< b.unusedBits.val.toUInt8))).toList

/-- `n` octets. -/
public def vector? (n : Nat) (bytes : List UInt8) : Option (Vector UInt8 n) :=
  if h : bytes.length = n then some ⟨bytes.toArray, by simpa using h⟩ else none

/-- The key of a `SubjectPublicKeyInfo`, or `none` for a key that is not modelled or does not
decode. -/
public def publicKey (spki : SubjectPublicKeyInfo) : Option PublicKey :=
  -- No key where OpenSSL's key decoders do not read the `SubjectPublicKeyInfo` (`keyDecodersRest`).
  if !spki.keyDecodable then none else
  let a := spki.algorithm
  let bytes := keyOctets spki.subjectPublicKey
  let noParameters (key : Option PublicKey) : Option PublicKey :=
    if a.parameters = none then key else none
  match KeyAlgorithm.ofOid? a.algorithm with
  -- OpenSSL deviates from RFC 3279 §2.3.1 and RFC 5756 §4: it ignores both algorithms'
  -- parameters. It also treats an OAEP-only key as a signing key, contrary to RFC 4055 §1.2.
  | some .rsaEncryption | some .rsaesOaep => rsaPublicKey bytes
  | some .rsassaPss => rsaPssPublicKey a.parameters bytes
  | some .ecPublicKey => ecPublicKey a.parameters bytes
  | some .ed25519 => noParameters ((vector? 32 bytes).map .ed25519)
  | some .ed448 => noParameters ((vector? 57 bytes).map .ed448)
  | some .x25519 => noParameters ((vector? 32 bytes).map .x25519)
  | some .x448 => noParameters ((vector? 56 bytes).map .x448)
  -- OpenSSL deviates from RFC 3279 §2.3.2: it also reads a DSA key under OIW's `dsa`
  -- (1.3.14.3.2.12).
  | some .dsa | some .dsaOiw =>
    (Spec.Dsa.publicKey? (a.parameters.bind OpenValue.toTlv?) bytes).map .dsa
  -- RFC 5280 §4.1 requires DER. RFC 9881 §4 and RFC 9909 §5 put the complete public-key
  -- octets in the BIT STRING. Both checks are enforced for these key types.
  | some (.mlDsa P) =>
    if spki.receivedAsDer ∧ spki.subjectPublicKey.unusedBits.val = 0 ∧
        bytes.length = Spec.Fips204.pkLength P then noParameters (some (.mlDsa P bytes))
    else none
  | some (.slhDsa P) =>
    if spki.receivedAsDer ∧ spki.subjectPublicKey.unusedBits.val = 0 ∧ bytes.length = 2 * P.n then
      noParameters (some (.slhDsa P bytes))
    else none
  | none => none

/-- An `id-ecPublicKey` key with `specifiedCurve` parameters, but for an SM2 key. -/
-- OpenSSL deviates from RFC 5480 §2.1.1 (specifiedCurve MUST NOT be used): on the path it refuses
-- these parameters only for keys that are EC keys to it, which an SM2 key is not.
public def explicitParameters (spki : SubjectPublicKeyInfo) : Bool :=
  KeyAlgorithm.ofOid? spki.algorithm.algorithm = some .ecPublicKey &&
    spki.algorithm.parameters matches some (.encoded _) &&
    !(publicKey spki matches some (.sm2 _))

/-- The binary curve and the point's octets of an `id-ecPublicKey` key on a binary curve. -/
public def binaryKey? (spki : SubjectPublicKeyInfo) :
    Option (Spec.EcBinary.BinaryCurve × List UInt8) :=
  if KeyAlgorithm.ofOid? spki.algorithm.algorithm = some .ecPublicKey then
    (binaryCurve? spki.algorithm.parameters).map (·, keyOctets spki.subjectPublicKey)
  else none

/-- `binaryBaseOfParameters?` of an `id-ecPublicKey` key's explicit parameters. -/
public def binaryBase? (spki : SubjectPublicKeyInfo) :
    Option (Spec.EcBinary.BinaryCurve × List UInt8) :=
  match KeyAlgorithm.ofOid? spki.algorithm.algorithm, spki.algorithm.parameters with
  | some .ecPublicKey, some (.encoded octets) => binaryBaseOfParameters? octets
  | _, _ => none

end Spec.Keys
