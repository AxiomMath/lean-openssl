module

public import HashFunction
public import Sha1
public import Sha2
public import Sha3
public import Sm3
public import Md5
public import Ripemd

/-!
# Hash functions, by their object identifiers

Sources:
- `DigestAlgorithm`, `DigestAlgorithm.hashFunction`: the SHA-1 and SHA-2 hash functions of
  [RFC 8017 Appendix B.1](https://www.rfc-editor.org/rfc/rfc8017#appendix-B.1) (written without
  MD2 and MD5), and the SHA-3 hash functions of
  [FIPS 202 §6.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=28)
- `DigestAlgorithm.oid`: `id-sha1` to `id-sha512-256` of
  [RFC 8017 Appendix C](https://www.rfc-editor.org/rfc/rfc8017#appendix-C); `id-sha3-224` to
  `id-sha3-512` (`hashAlgs` 7 to 10) of NIST's
  [Computer Security Objects Register](https://csrc.nist.gov/projects/computer-security-objects-register/algorithm-registration)
- `HashAlgorithm`, `HashAlgorithm.oid`: the hash functions of
  [RFC 4055 §2.1](https://www.rfc-editor.org/rfc/rfc4055#section-2.1), SHA-3 and SHAKE
  ([RFC 9688 §2](https://www.rfc-editor.org/rfc/rfc9688#section-2),
  [RFC 8702 §2](https://www.rfc-editor.org/rfc/rfc8702#section-2)), SM3 (spec/hash/sm3), MD5
  (RFC 8017 Appendix C), RIPEMD-160 (spec/hash/ripemd) and BLAKE2
  ([RFC 7693 §4](https://www.rfc-editor.org/rfc/rfc7693#section-4)). The table also recognizes
  legacy MD4, MDC-2 and Whirlpool identifiers.
-/

namespace Spec.Algorithms

/-- The hash functions that a `DigestInfo` names. -/
public inductive DigestAlgorithm where
  | sha1 | sha224 | sha256 | sha384 | sha512 | sha512_224 | sha512_256
  | sha3_224 | sha3_256 | sha3_384 | sha3_512
  deriving @[expose] DecidableEq, Repr

public def DigestAlgorithm.hashFunction : DigestAlgorithm → Spec.HashFunction
  | .sha1 => Spec.Sha1.hashFunction
  | .sha224 => Spec.Sha2.hashFunction .sha224
  | .sha256 => Spec.Sha2.hashFunction .sha256
  | .sha384 => Spec.Sha2.hashFunction .sha384
  | .sha512 => Spec.Sha2.hashFunction .sha512
  | .sha512_224 => Spec.Sha2.hashFunction .sha512_224
  | .sha512_256 => Spec.Sha2.hashFunction .sha512_256
  | .sha3_224 => Spec.Sha3.hashFunction .sha3_224
  | .sha3_256 => Spec.Sha3.hashFunction .sha3_256
  | .sha3_384 => Spec.Sha3.hashFunction .sha3_384
  | .sha3_512 => Spec.Sha3.hashFunction .sha3_512

/-- The OID of the hash function, which names it in an `AlgorithmIdentifier`. -/
public def DigestAlgorithm.oid : DigestAlgorithm → List Nat
  | .sha1 => [1, 3, 14, 3, 2, 26]
  | .sha224 => [2, 16, 840, 1, 101, 3, 4, 2, 4]
  | .sha256 => [2, 16, 840, 1, 101, 3, 4, 2, 1]
  | .sha384 => [2, 16, 840, 1, 101, 3, 4, 2, 2]
  | .sha512 => [2, 16, 840, 1, 101, 3, 4, 2, 3]
  | .sha512_224 => [2, 16, 840, 1, 101, 3, 4, 2, 5]
  | .sha512_256 => [2, 16, 840, 1, 101, 3, 4, 2, 6]
  | .sha3_224 => [2, 16, 840, 1, 101, 3, 4, 2, 7]
  | .sha3_256 => [2, 16, 840, 1, 101, 3, 4, 2, 8]
  | .sha3_384 => [2, 16, 840, 1, 101, 3, 4, 2, 9]
  | .sha3_512 => [2, 16, 840, 1, 101, 3, 4, 2, 10]

/-- The SHA family. -/
public def digestAlgorithms : List DigestAlgorithm :=
  [.sha1, .sha224, .sha256, .sha384, .sha512, .sha512_224, .sha512_256, .sha3_224, .sha3_256,
    .sha3_384, .sha3_512]

/-- A hash function of RSASSA-PSS. -/
-- OpenSSL deviates from RFC 4055 §§2.2 and 3.1: in PSS parameters it accepts hashes beyond
-- the SHA-1 and four SHA-2 identifiers listed in §2.1. Some known OIDs only decode.
public inductive HashAlgorithm where
  | digest (d : DigestAlgorithm)
  | sm3 | md5 | ripemd160
  | md4 | mdc2 | shake128 | shake256 | whirlpool | blake2b512 | blake2s256
  deriving @[expose] DecidableEq

public def HashAlgorithm.oid : HashAlgorithm → List Nat
  | .digest d => d.oid
  | .sm3 => [1, 2, 156, 10197, 1, 401]
  | .md5 => [1, 2, 840, 113549, 2, 5]
  | .ripemd160 => [1, 3, 36, 3, 2, 1]
  | .md4 => [1, 2, 840, 113549, 2, 4]
  | .mdc2 => [2, 5, 8, 3, 101]
  | .shake128 => [2, 16, 840, 1, 101, 3, 4, 2, 11]
  | .shake256 => [2, 16, 840, 1, 101, 3, 4, 2, 12]
  | .whirlpool => [1, 0, 10118, 3, 0, 55]
  | .blake2b512 => [1, 3, 6, 1, 4, 1, 1722, 12, 2, 1, 16]
  | .blake2s256 => [1, 3, 6, 1, 4, 1, 1722, 12, 2, 2, 8]

public def HashAlgorithm.all : List HashAlgorithm :=
  digestAlgorithms.map .digest ++
    [.sm3, .md5, .ripemd160, .md4, .mdc2, .shake128, .shake256, .whirlpool, .blake2b512,
      .blake2s256]

public def HashAlgorithm.ofOid? (oid : List Nat) : Option HashAlgorithm :=
  all.find? (·.oid = oid)

/-- The hash function, for the ones that a signature may use. -/
-- Unspecified in RFC 4055 §2.1; OpenSSL's choice: it knows the others, but signatures with them
-- fail.
public def HashAlgorithm.hashFunction? : HashAlgorithm → Option Spec.HashFunction
  | .digest d => some d.hashFunction
  | .sm3 => some Spec.Sm3.hashFunction
  | .md5 => some Spec.Md5.hashFunction
  | .ripemd160 => some Spec.Ripemd.hashFunction
  | _ => none

/-- The security strength in bits: half the length of the output (16 octets for SHAKE128), but 64
for SHA-1 and 39 for MD5, the cost of their known chosen-prefix collisions. -/
-- Unspecified in RFC 4055 §2.1; OpenSSL's choice.
public def HashAlgorithm.securityBits : HashAlgorithm → Nat
  | .digest .sha1 => 64
  | .digest d => 4 * d.hashFunction.L
  | .md5 => 39
  | .ripemd160 => 80
  | .md4 | .mdc2 | .shake128 => 64
  | .sm3 | .shake256 | .blake2s256 => 128
  | .whirlpool | .blake2b512 => 256

end Spec.Algorithms
