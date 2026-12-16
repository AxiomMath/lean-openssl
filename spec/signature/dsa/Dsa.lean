module

public import HashFunction
public import Asn1
import Ber
import Sha1
import Sha2
import IntegerEncoding
import Ecdsa

/-!
# DSA signature verification, and its use in X.509

Sources: The DSA is in no current standard of its own. [FIPS 186-5 §4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf#page=25), the current Digital Signature
Standard, allows it to verify signatures generated before that standard's implementation date.
It refers to FIPS 186-4 (now withdrawn) for the algorithm.
ISO/IEC 14888-3:2018 also specifies the DSA, but is not freely available.

- `verify`: [FIPS 186-4 §4.7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-4.pdf#page=29), steps
  1–3, with the hash value `h` as an input
- `inverse`, `euclid`: [FIPS 186-5 Appendix B.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf#page=62)
- `PublicKey`, `publicKey?`: `Dss-Parms` and `DSAPublicKey` of
  [RFC 3279 §2.3.2](https://www.rfc-editor.org/rfc/rfc3279#section-2.3.2)
- `verifyDer`: `verify` with `h = Hash(M')`
  ([FIPS 186-4 §4.7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-4.pdf#page=29) step 2) on a `Dss-Sig-Value`
  ([RFC 3279 §2.2.2](https://www.rfc-editor.org/rfc/rfc3279#section-2.2.2)), which has the
  encoding of `ECDSA-Sig-Value` (spec/signature/ecdsa)
-/

namespace Spec.Dsa

open Spec.Modarith (bits os2ip)
open Spec.Asn1

/-! ## Verification -/

/-- Steps 3–7: from `i, j, y2, y1`, the final `i` and `y2`. -/
def euclid (i j : Nat) (y2 y1 : Int) : Nat × Int :=
  if j > 0 then
    let quotient := i / j
    let remainder := i - j * quotient
    let y := y2 - y1 * quotient
    euclid j remainder y1 y
  else (i, y2)
termination_by j
decreasing_by rw [← Nat.mod_def]; exact Nat.mod_lt _ (by omega)

/-- `z⁻¹ mod a`, or `none` for ERROR. -/
def inverse (z a : Nat) : Option Nat :=
  if 0 < z ∧ z < a then
    let (i, y2) := euclid a z 0 1
    if i ≠ 1 then none else some (y2 % a).toNat
  else none

/-- The domain parameters `p`, `q`, `g` and the public key `y`. -/
public structure PublicKey where
  p : Nat
  q : Nat
  g : Nat
  y : Int
  deriving Repr, @[expose] DecidableEq

/-- Whether `(r, s)` is a signature of the hash value `h` under `key`. -/
def verify (key : PublicKey) (r s : Nat) (h : List UInt8) : Bool :=
  let ⟨p, q, g, y⟩ := key
  -- OpenSSL deviates from FIPS 186-4 §4.2: it checks N (160, 224 or 256 bits) but not L, and it
  -- rejects an even p and a p of more than 10000 bits. Of the pairs (L, N) that §4.2 does not
  -- allow, the security level refuses those below 112 bits, such as 2048/160, but accepts others,
  -- such as 3072/224 or 4096/256.
  if !([160, 224, 256].contains (bits q)) || p % 2 == 0 || 10000 < bits p then false
  -- OpenSSL deviates from FIPS 186-4 §§4.3 and 4.7, which require assurance of parameter and key
  -- validity: it accepts parameters outside §4.1, including g = 1 and y = 1.
  else if 0 < r ∧ r < q ∧ 0 < s ∧ s < q then
    match inverse s q with
    | none => false
    | some w =>
      let z := Spec.Modarith.bits2int (bits q) h
      let u1 := (z * w) % q
      let u2 := (r * w) % q
      -- `(g ^ u1 * y ^ u2) mod p`.
      -- Unspecified in FIPS 186-4 §4.1 (outside its domain); OpenSSL's choice: it uses the
      -- magnitude of a negative y and takes the product as zero when g is divisible by p, even
      -- if u1 = 0.
      let v := (if g % p = 0 then 0 else Nat.powMod g u1 p * Nat.powMod y.natAbs u2 p % p) % q
      v = r
  else false

/-! ## X.509 -/

/-- The key of a `SubjectPublicKeyInfo` with `id-dsa`, from the parameters of its algorithm and
the octets of its `subjectPublicKey`. -/
public def publicKey? (parameters : Option Tlv) (keyBits : List UInt8) : Option PublicKey :=
  -- OpenSSL deviates from RFC 3279 §2.3.2: it does not take omitted parameters from the
  -- issuer's key, and such a key does not decode. And from RFC 3279 §2.3.2 and RFC 5280 §4.1
  -- (DER): it reads the `DSAPublicKey` as BER, and ignores the octets after it.
  match parameters.bind sequence?, readBer keyBits with
  | some [p, q, g], some (y, _) =>
    match nonNegativeIntegerValue? p, nonNegativeIntegerValue? q, nonNegativeIntegerValue? g,
      int? y with
    | some p, some q, some g, some y => some ⟨p, q, g, y⟩
    | _, _, _, _ => none
  | _, _ => none

/-- Whether `sig`, a DER-encoded `Dss-Sig-Value`, is a signature of `message` under `key`. -/
public def verifyDer (H : HashFunction) (key : PublicKey) (sig message : List UInt8) : Bool :=
  match Spec.Ecdsa.decodeSigValue sig with
  | some (r, s) => verify key r s (H.hash message).toList
  | none => false

end Spec.Dsa
