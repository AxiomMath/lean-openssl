# lean-openssl

A Lean 4 specification of the TLS 1.3 client in [OpenSSL 4.1.0](https://github.com/openssl/openssl/tree/2f4e3a5fec05394068cfa7379890ab552483a8a6) and the cryptography it uses.

- [TLS specification](spec/README.md).
- [RSA-PSS security proof](security-proofs/rsa-pss/README.md), including the [unforgeability theorem](security-proofs/rsa-pss/RsaPss.lean#L70).
- [HTTPS example](tls-app/README.md) using the verified reference implementation. Its sockets and host I/O are unverified.

With [elan](https://github.com/leanprover/elan) installed:

```sh
make check    # fetch the Mathlib cache, build, and run the audits
make tls-app  # build just the HTTPS example
tls-app/.lake/build/bin/tls-app axiommath.ai
```
