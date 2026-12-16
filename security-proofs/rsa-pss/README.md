# RSA-PSS security

Here, we prove that [`Spec.RsaVerify.pssVerify`](../../spec/signature/rsaverify/RsaVerify.lean#L192) is the verification algorithm of a secure signature scheme. The scheme uses a two-prime key generator as in [RFC 8017 §3](https://www.rfc-editor.org/rfc/rfc8017#section-3) and the signer of [RFC 8017 §8.1.1](https://www.rfc-editor.org/rfc/rfc8017#section-8.1.1).

The verification algorithm comes from our OpenSSL model and includes [deviations from the RFC](../../spec/signature/rsaverify/RsaVerify.lean#L198). So we show that security holds despite these deviations.

Our proof builds on [VCVio](https://github.com/Verified-zkEVM/VCVio), a Lean library for reasoning about cryptographic games [VCVio].

## The statement

Informally, the main statement is: in the random-oracle model, for any efficient adversary $\mathcal{A}$ that wins the EUF-CMA (existential unforgeability under chosen-message attack) game, there exists an efficient adversary $\mathcal{B}$ that breaks the RSA assumption [RSA78] with almost the same probability.

The adversary $\mathcal{B}$, called the *reduction*, is a wrapper around $\mathcal{A}$. It is a program for a [minimal virtual machine](../machine/Machine.lean). To make "efficient" precise, the theorem bounds two values:

- The size of the program. This rules out a program with a huge table, for example one with the private key of every modulus. Such a program breaks RSA without the forger.
- The cost of the program, that is, the sum of the prices of its steps:
  - The cost is polynomial in the key size. This rules out brute force, such as trying all $x < n$.
  - The cost is polynomial in the number of queries of $\mathcal{A}$ and in the number of octets that $\mathcal{A}$ writes. So if $\mathcal{A}$ runs in polynomial time, $\mathcal{B}$ does too.
  - For example, for 2048-bit keys, 256-bit hashes, $e < 2^{17}$ and $Q$ queries, the cost is at most $2^{32} (Q + 2^{9})$ plus $2^6$ for each octet that $\mathcal{A}$ writes.

The closest academic paper is [Jonsson]. The statement and the exact bounds differ from it, but the reduction (hidden in the proof) follows the same idea.

## Trusted files and what to audit

- [RsaPss.lean](RsaPss.lean) defines the scheme and states the theorem.
- [RsaPss/KeyGeneration.lean](RsaPss/KeyGeneration.lean) defines the valid samples `(p, q, e)` and derives a `PublicKey` with `(n, e)` and a `SecretKey` with `(n, d)`.
- [RsaPss/Assumption.lean](RsaPss/Assumption.lean) defines the RSA inversion game, with the same key generator as the signer.
- [RsaPss/Signer.lean](RsaPss/Signer.lean) implements RFC 8017 §§8.1.1, 9.1.1 and B.2.1 with the RFC step numbers.
- [../machine/Machine.lean](../machine/Machine.lean) defines the machine and the price of each step. Most important: real hardware must do each step in time at most a constant times its price. For example:
  - Adding two numbers costs the sum of their sizes.
  - Multiplying two numbers costs the product of their sizes.

## References

All comments and documents in this directory cite these sources by their key, for example
`[Jonsson], Lemma 8.1`.

- **[Coron]** Jean-Sébastien Coron, *Optimal Security Proofs for PSS and Other Signature Schemes*, EUROCRYPT 2002, LNCS 2332, 2002. https://doi.org/10.1007/3-540-46035-7_18
- **[Jonsson]** Jakob Jonsson, *Security Proofs for the RSA-PSS Signature Scheme and Its Variants*, Cryptology ePrint Archive, Report 2001/053, 2001. https://eprint.iacr.org/2001/053
- **[RFC 8017]** Kathleen Moriarty, Burt Kaliski, Jakob Jonsson and Andreas Rusch, *PKCS #1: RSA Cryptography Specifications Version 2.2*, RFC 8017, 2016. https://www.rfc-editor.org/rfc/rfc8017
- **[RSA78]** Ronald L. Rivest, Adi Shamir and Leonard Adleman, *A Method for Obtaining Digital Signatures and Public-Key Cryptosystems*, Communications of the ACM 21(2), 1978. https://doi.org/10.1145/359340.359342
- **[VCVio]** Devon Tuma, Quang Dao, James Waters, Alexander Hicks and Nicholas Hopper, *VCVio: Verified Cryptography in Lean via Oracle Effects and Handlers*, Cryptology ePrint Archive, Report 2026/899, 2026. https://eprint.iacr.org/2026/899

AI agents wrote the proof and had access to the sources above.

## Caveats and future work

This work is a demo. It shows how to prove a security property of the RSA-PSS verifier in the Lean OpenSSL model.

We know of these limitations and plan to remove them:

- [Jonsson] proves strong unforgeability: the forger cannot make any new signature, not even for a message that was already signed. We prove only standard unforgeability: the forger cannot sign a new message.
- We chose the prices of the cost model ourselves. Its main claim, that real hardware does each step in time at most a constant times its price, is not proved. Adopting [Caliper](https://github.com/zksecurity/caliper) would make the concrete cost bounds more meaningful.
- The security and cost bounds are not tight.

## Build

```sh
lake exe cache get                                                # download the prebuilt Mathlib files
lake build                                                        # build the proof and check its axioms
lake lean ../../tools/security-proofs/CheckRsaPss.lean            # check that the theorem uses nothing from Proofs/
python3 ../../tools/security-proofs/tcb_size.py . > tcb_size.csv  # update the line counts of the trusted files
```
