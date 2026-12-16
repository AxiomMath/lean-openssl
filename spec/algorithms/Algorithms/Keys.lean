module

public import Algorithms.Signatures

/-!
# Public key algorithms, by their object identifiers

Sources: [RFC 3279 §2.3](https://www.rfc-editor.org/rfc/rfc3279#section-2.3),
[RFC 4055 §1.2](https://www.rfc-editor.org/rfc/rfc4055#section-1.2),
[RFC 5480 §2.1.1](https://www.rfc-editor.org/rfc/rfc5480#section-2.1.1),
[RFC 8410 §3](https://www.rfc-editor.org/rfc/rfc8410#section-3),
[RFC 9881 §2](https://www.rfc-editor.org/rfc/rfc9881#section-2) and
[RFC 9909 §3](https://www.rfc-editor.org/rfc/rfc9909#section-3).
-/

namespace Spec.Algorithms

public inductive KeyAlgorithm where
  | rsaEncryption | rsaesOaep | rsassaPss
  | ecPublicKey | ed25519 | ed448 | x25519 | x448 | dsa | dsaOiw
  | mlDsa (P : Spec.Fips204.ParameterSet)
  | slhDsa (P : Spec.SlhDsa.ParameterSet)
  deriving @[expose] DecidableEq

public def KeyAlgorithm.oid : KeyAlgorithm → Option (List Nat)
  | .rsaEncryption => some (pkcs1 1)
  | .rsaesOaep => some (pkcs1 7)
  | .rsassaPss => some (pkcs1 10)
  | .ecPublicKey => some [1, 2, 840, 10045, 2, 1]
  | .ed25519 => some (edwards 112)
  | .ed448 => some (edwards 113)
  | .x25519 => some (edwards 110)
  | .x448 => some (edwards 111)
  | .dsa => some [1, 2, 840, 10040, 4, 1]
  -- OIW's `dsa` (1.3.14.3.2.12), which no current standard defines.
  | .dsaOiw => some [1, 3, 14, 3, 2, 12]
  | .mlDsa P => (mlDsaArcs.lookup P).map sigAlgs
  | .slhDsa P => (slhDsaArcs.lookup P).map sigAlgs

public def KeyAlgorithm.all : List KeyAlgorithm :=
  [.rsaEncryption, .rsaesOaep, .rsassaPss, .ecPublicKey, .ed25519, .ed448, .x25519, .x448, .dsa,
    .dsaOiw] ++
    mlDsaArcs.map (.mlDsa ·.1) ++ slhDsaArcs.map (.slhDsa ·.1)

public def KeyAlgorithm.ofOid? (oid : List Nat) : Option KeyAlgorithm :=
  all.find? (·.oid = some oid)

end Spec.Algorithms
