# Run the TLS client spec

`TlsReference` compiles the TLS 1.3 client in [`spec/`](../spec/Spec.lean) so you can test it directly against an OpenSSL server. [`TlsReference.verified`](TlsReference.lean) uses the spec itself, including proved optimizations such as double-and-add for ECDSA. [`TlsReference/Checks.lean`](TlsReference/Checks.lean) audits the implementation.

[`TlsLib`](TlsLib/) supplies TCP, randomness, the clock, and PEM certificate loading. [`tls-app`](Main.lean) uses it to send `GET /` on port 443 and print the HTTP status line. From the repository root, run

```sh
make tls-app
tls-app/.lake/build/bin/tls-app axiommath.ai
```

The default CA bundles are `/etc/ssl/certs/ca-certificates.crt` and `/etc/ssl/cert.pem`. If your system bundle is out of date, set `SSL_CERT_FILE` to a current PEM bundle. For a test server, use its CA's bundle and the hostname on its certificate.
