# SPEC: primes and the prime field `GF p`

Authority: elementary number theory, no standard. Fermat's little theorem,
and Pocklington's criterion (1914) in its `n - 1` form: a factored part `F` of
`n - 1` with `F² > n` suffices.

This package is generic mathematics. It proves, from scratch (no Mathlib), the number theory the elliptic-curve
packages need, for all inputs. It knows nothing of P-256, P-384 or
`2^255 - 19`: the curve packages state their primes, prove them prime with
certificates checked here, and read their `Nat` field arithmetic as `GF p`.

`PrimeField` (namespace `Spec.PrimeField`):

* `IsPrime`, Euclid's lemma (`IsPrime.dvd_mul`), the binomial theorem
  (`add_one_pow`), and **Fermat's little theorem** (`IsPrime.fermat`:
  `a^(p-1) % p = 1` when `p ∤ a`).
* **Pocklington's criterion** (`IsPrime.of_pocklington`): a list of pairwise
  coprime primes `q` with product `F ∣ n - 1`, `F² > n`, and witnesses `a` with
  `a^(n-1) ≡ 1` and `gcd(a^((n-1)/q) - 1, n) = 1`, all checked by
  `pocklingtonCheck pow`. The check is generic in the exponentiation `pow`; the
  theorem asks only that `pow b e m = b ^ e % m` for `m ≠ 0`. The curve
  packages pass core's square-and-multiply `Nat.powMod` with `Nat.powMod_def`
  (`IsPrime.of_pocklington_powMod`),
  so a certificate for a 256-bit prime is a few `decide +kernel` calls. `IsPrime.of_trial` covers the small primes at the
  leaves.
* `GF p` (`Fin p`): a `Lean.Grind.CommRing` for `p ≠ 0`, and for a prime `p`
  (`PrimeModulus p`) a `Lean.Grind.Field` with `x⁻¹ = x^(p-2)`
  (`GF.inv_eq_pow`), so that `grind` proves identities in it; the casts that
  read `Nat` arithmetic modulo `p` (`a * b % p`, `(a + p - b % p) % p`) as
  field arithmetic (`GF.natCast_mul_mod`, `GF.natCast_add_mod`,
  `GF.natCast_sub_mod`); and square roots (`GF.sq_eq_sq`, Euler's criterion
  `GF.pow_half_eq`).

`PrimeFieldCurves`: Pocklington certificates for `p` and `n` of P-256 and
P-384, and the small primes of the example curves, as `PrimeModulus`
instances.

Used by `spec/base` (`ZMod`), `spec/signature/ecdsa` (`Curve`, `EcdsaTheorems`),
`spec/curves/curve25519` (`Curve25519EdwardsTheorems`),
`spec/signature/ed25519` (`Ed25519Theorems`) and `spec/key-exchange/x25519` (`X25519LadderTheorems`).

A default target: it builds in seconds. No dependencies, no ABI, no exports
and no contract checker.
