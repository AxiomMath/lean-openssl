# Reading the spec

[Spec.lean](Spec.lean) defines what it means for an implementation of the TLS 1.3 client to be correct.

## TLS

Start with [the client handshake](tls/Client.lean) to follow a connection from ClientHello through server authentication to application traffic. Start with [the OpenSSL calls](tls/Connection.lean) to see what an application observes when it calls the library or moves bytes through a memory BIO.

| To review | Read |
| --- | --- |
| Which message the client sends or expects next | [Client](tls/Client.lean) |
| How a handshake message is built or handled | [Messages](tls/Messages/) |
| Which server replies and certificates the client accepts | [Hello checks](tls/Messages/HelloChecks.lean), [authentication messages](tls/Messages/Validation.lean), and [certificate policy](tls/CertificatePolicy.lean) |
| How TLS values are represented on the wire | [Wire](tls/Wire.lean) and [the presentation language](tls/Wire/Presentation.lean) |
| How the transcript and negotiated suite determine secrets | [Key schedule](tls/KeySchedule.lean) |
| How a record is protected or opened | [Record protection](tls/Records/Protection.lean) |
| How the client consumes or emits records with its current keys | [Record input](tls/Records/Input.lean), [output](tls/Records/Output.lean), and [keys](tls/Records/Keys.lean) |
| How the client suspends and resumes across library calls | [Connection driver](tls/Connection/Driver.lean) and [state](tls/Connection/State.lean) |

## Cryptography and certificates

The cryptographic schemes are grouped by operation in `hash/`, `mac-kdf/`, `symmetric-encryption/`, `key-exchange/`, and `signature/`. For example, [X25519MLKEM768](key-exchange/x25519mlkem768/X25519MlKem768.lean) combines the adjacent X25519 and ML-KEM schemes.

[Curves](curves/) holds the shared parameters, point operations, and encodings. To review ECDSA verification, read the [prime-field](signature/ecdsa/Ecdsa.lean) or [binary-field](signature/ecdsa/BinaryEcdsa.lean) verifier. To see how a certificate identifies the curve of its key, read [EC parameters](pki/keys/EcParameters.lean).

`algorithms/` identifies hashes, signature schemes, and key types by object identifier. `pki/` interprets keys and validates certificates. `encoding/` holds formats such as ASN.1. `base/` provides shared definitions including bytes and integer encodings, and `drbg/` specifies the random bit generators.

The companion `*Theorems.lean` files contain proofs and examples.

`spec/generated/` holds the OpenSSL object identifier table, generated from the pinned public
OpenSSL source (`tools/oid-registry/openssl-rev`) and committed, so a build needs no network.
`make oid-registry` regenerates it with Git, Python 3 and Perl.
The spec size excludes this directory and includes the lookup rule
in `pki/oid-registry/`.
