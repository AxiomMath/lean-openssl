module

public import Algorithms.Hashes
public import MlDsa
public import SlhDsa

/-!
# Signature algorithms, by their object identifiers

Sources:
- File: RSASSA-PKCS1-v1_5: [RFC 3279 §2.2.1](https://www.rfc-editor.org/rfc/rfc3279#section-2.2.1),
  [RFC 4055 §5](https://www.rfc-editor.org/rfc/rfc4055#section-5),
  [RFC 8017 Appendix C](https://www.rfc-editor.org/rfc/rfc8017#appendix-C) and
  [RFC 9688 §3.1](https://www.rfc-editor.org/rfc/rfc9688#section-3.1); RSASSA-PSS:
  [RFC 4055 §3](https://www.rfc-editor.org/rfc/rfc4055#section-3)
- File: ECDSA: [RFC 3279 §2.2.3](https://www.rfc-editor.org/rfc/rfc3279#section-2.2.3),
  [RFC 5758 §3.2](https://www.rfc-editor.org/rfc/rfc5758#section-3.2),
  [RFC 9688 §3.2](https://www.rfc-editor.org/rfc/rfc9688#section-3.2) and
  [SEC 1 v2.0 Appendix C.5](https://www.secg.org/sec1-v2.pdf#page=115)
- File: DSA: [RFC 3279 §2.2.2](https://www.rfc-editor.org/rfc/rfc3279#section-2.2.2),
  [RFC 5758 §3.1](https://www.rfc-editor.org/rfc/rfc5758#section-3.1), and for SHA-384 and
  SHA-512 NIST's
  [CSOR](https://csrc.nist.gov/projects/computer-security-objects-register/algorithm-registration)
- File: Ed25519, Ed448: [RFC 8410 §3](https://www.rfc-editor.org/rfc/rfc8410#section-3); ML-DSA:
  [RFC 9881 §2](https://www.rfc-editor.org/rfc/rfc9881#section-2); SLH-DSA:
  [RFC 9909 §3](https://www.rfc-editor.org/rfc/rfc9909#section-3); SM2 with SM3: Annex A of
  [GB/T 33560-2017](https://openstd.samr.gov.cn/bzgk/std/newGbInfo?hcno=252CF0F72A7BE339A56DEA7D774E8994)
- File: the legacy ones: MD2 and MD5 with RSA in RFC 8017 Appendix C; the others in no current
  standard
-/

namespace Spec.Algorithms

/-- `pkcs-1.n`, `1.2.840.113549.1.1.n`. -/
public def pkcs1 (n : Nat) : List Nat := [1, 2, 840, 113549, 1, 1, n]
/-- NIST's `sigAlgs.n`, `2.16.840.1.101.3.4.3.n`. -/
public def sigAlgs (n : Nat) : List Nat := [2, 16, 840, 1, 101, 3, 4, 3, n]
/-- ANSI X9.62's `signatures.n`, `1.2.840.10045.4.n`. -/
def x962Signatures (n : List Nat) : List Nat := [1, 2, 840, 10045, 4] ++ n
/-- OIW's `algorithms.n`, `1.3.14.3.2.n`. -/
def oiw (n : Nat) : List Nat := [1, 3, 14, 3, 2, n]
/-- The `id-edwards-curve-algs.n` of RFC 8410, `1.3.101.n`. -/
public def edwards (n : Nat) : List Nat := [1, 3, 101, n]

/-- The parameter sets of ML-DSA and of SLH-DSA, each with the last arc of its OID `sigAlgs.n`. -/
public def mlDsaArcs : List (Spec.Fips204.ParameterSet × Nat) :=
  [(Spec.Fips204.ML_DSA_44, 17), (Spec.Fips204.ML_DSA_65, 18), (Spec.Fips204.ML_DSA_87, 19)]
public def slhDsaArcs : List (Spec.SlhDsa.ParameterSet × Nat) :=
  open Spec.SlhDsa in
  [(SLH_DSA_SHA2_128s, 20), (SLH_DSA_SHA2_128f, 21), (SLH_DSA_SHA2_192s, 22),
    (SLH_DSA_SHA2_192f, 23), (SLH_DSA_SHA2_256s, 24), (SLH_DSA_SHA2_256f, 25),
    (SLH_DSA_SHAKE_128s, 26), (SLH_DSA_SHAKE_128f, 27), (SLH_DSA_SHAKE_192s, 28),
    (SLH_DSA_SHAKE_192f, 29), (SLH_DSA_SHAKE_256s, 30), (SLH_DSA_SHAKE_256f, 31)]

public inductive SignatureAlgorithm where
  | rsaPkcs1 (d : DigestAlgorithm)
  | rsaPss
  | ecdsa (d : DigestAlgorithm)
  -- SEC 1 Appendix C.5: only ecdsa-with-Specified names the hash in its parameters.
  | ecdsaWithSHA1 | ecdsaWithRecommended | ecdsaWithSpecified
  | dsa (d : DigestAlgorithm)
  | ed25519 | ed448 | sm2WithSm3
  | mlDsa (P : Spec.Fips204.ParameterSet)
  | slhDsa (P : Spec.SlhDsa.ParameterSet)
  -- With MD2, MD4, MD5, MDC-2, RIPEMD-160, and MD5, SHA-1 and SHA (SHA-0) under their OIW OIDs.
  -- Unspecified in RFC 5280 §4.1.1.2; OpenSSL's choice: the security level refuses them before any
  -- verification; it knows the OID of SHA (SHA-0) but not the hash function.
  | md2WithRSA | md4WithRSA | md5WithRSA | mdc2WithRSA | ripemd160WithRSA
  | md5WithRSAOiw | sha1WithRSAOiw | shaWithRSAOiw | dsaWithSHA1Oiw | dsaWithSHAOiw
  deriving @[expose] DecidableEq

/-- The OID of the algorithm, for the hash functions that it has one with. -/
public def SignatureAlgorithm.oid : SignatureAlgorithm → Option (List Nat)
  | .rsaPkcs1 d => some <| match d with
    | .sha1 => pkcs1 5
    | .sha224 => pkcs1 14
    | .sha256 => pkcs1 11
    | .sha384 => pkcs1 12
    | .sha512 => pkcs1 13
    | .sha512_224 => pkcs1 15
    | .sha512_256 => pkcs1 16
    | .sha3_224 => sigAlgs 13
    | .sha3_256 => sigAlgs 14
    | .sha3_384 => sigAlgs 15
    | .sha3_512 => sigAlgs 16
  | .rsaPss => some (pkcs1 10)
  | .ecdsa d => match d with
    | .sha224 => some (x962Signatures [3, 1])
    | .sha256 => some (x962Signatures [3, 2])
    | .sha384 => some (x962Signatures [3, 3])
    | .sha512 => some (x962Signatures [3, 4])
    | .sha3_224 => some (sigAlgs 9)
    | .sha3_256 => some (sigAlgs 10)
    | .sha3_384 => some (sigAlgs 11)
    | .sha3_512 => some (sigAlgs 12)
    | _ => none
  | .ecdsaWithSHA1 => some (x962Signatures [1])
  | .ecdsaWithRecommended => some (x962Signatures [2])
  | .ecdsaWithSpecified => some (x962Signatures [3])
  -- Unspecified in RFC 5758 §3.1; OpenSSL's choice: not `id-dsa-with-sha3-224` to
  -- `id-dsa-with-sha3-512`, which it does not know in certificates.
  | .dsa d => match d with
    | .sha1 => some [1, 2, 840, 10040, 4, 3]
    | .sha224 => some (sigAlgs 1)
    | .sha256 => some (sigAlgs 2)
    | .sha384 => some (sigAlgs 3)
    | .sha512 => some (sigAlgs 4)
    | _ => none
  | .ed25519 => some (edwards 112)
  | .ed448 => some (edwards 113)
  | .sm2WithSm3 => some [1, 2, 156, 10197, 1, 501]
  | .mlDsa P => (mlDsaArcs.lookup P).map sigAlgs
  | .slhDsa P => (slhDsaArcs.lookup P).map sigAlgs
  | .md2WithRSA => some (pkcs1 2)
  | .md4WithRSA => some (pkcs1 3)
  | .md5WithRSA => some (pkcs1 4)
  | .mdc2WithRSA => some [2, 5, 8, 3, 100]
  | .ripemd160WithRSA => some [1, 3, 36, 3, 3, 1, 2]
  | .md5WithRSAOiw => some (oiw 3)
  | .sha1WithRSAOiw => some (oiw 29)
  | .shaWithRSAOiw => some (oiw 15)
  | .dsaWithSHA1Oiw => some (oiw 27)
  | .dsaWithSHAOiw => some (oiw 13)

/-- The algorithms that have an OID. -/
public def SignatureAlgorithm.all : List SignatureAlgorithm :=
  let all : List SignatureAlgorithm :=
    digestAlgorithms.map .rsaPkcs1 ++ digestAlgorithms.map .ecdsa ++ digestAlgorithms.map .dsa ++
      mlDsaArcs.map (.mlDsa ·.1) ++ slhDsaArcs.map (.slhDsa ·.1) ++
      [.rsaPss, .ecdsaWithSHA1, .ecdsaWithRecommended, .ecdsaWithSpecified, .ed25519, .ed448,
        .sm2WithSm3, .md2WithRSA, .md4WithRSA, .md5WithRSA, .mdc2WithRSA, .ripemd160WithRSA,
        .md5WithRSAOiw, .sha1WithRSAOiw, .shaWithRSAOiw, .dsaWithSHA1Oiw, .dsaWithSHAOiw]
  all.filter (·.oid.isSome)

public def SignatureAlgorithm.ofOid? (oid : List Nat) : Option SignatureAlgorithm :=
  all.find? (·.oid = some oid)

end Spec.Algorithms
