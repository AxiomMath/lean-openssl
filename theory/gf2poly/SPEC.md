# SPEC: binary polynomials, `GF(2^m)`, and Rabin's irreducibility test

Authority: elementary algebra, no standard. Rabin's test (M. O. Rabin,
*Probabilistic algorithms in finite fields*, 1980): `f` of degree `m` is
irreducible over `F₂` iff `x^(2^m) ≡ x (mod f)` and `gcd(x^(2^(m/q)) − x, f) = 1`
for each prime `q ∣ m`.

This package is generic mathematics, from scratch (no Mathlib). It never
imports a spec. A binary polynomial is the `Nat` whose bit `i` is the
coefficient of `xⁱ`, as in spec/curves/binary, and `clmul`, `polyMod` and `euclid`
are spec/curves/binary's, word for word.

`Gf2Poly` (namespace `Spec.Gf2Poly`):

* `Ring`: `(Nat, ^^^, clmul)` is a commutative ring (`clmul_comm`,
  `clmul_assoc`, `clmul_xor`, `xor_clmul`, `clmul_one`), and degrees
  (`Nat.log2`) add (`log2_clmul`), so `clmul` has no zero divisors.
* `Mod`: divisibility `PDvd`, and division with remainder: for `f ≠ 0`,
  `polyMod u f` has degree below `deg f` and differs from `u` by a multiple
  of `f` (`polyMod_lt`, `polyMod_dvd`), which determines it
  (`polyMod_unique`); so it respects `^^^` and `clmul` (`polyMod_xor`,
  `polyMod_clmul_polyMod`).
* `Euclid`: `Irreducible`, and the extended Euclidean algorithm `euclid`:
  it inverts `a` modulo `f` when `a` and `f` are coprime (`euclid_spec`), so
  for an irreducible `f` every nonzero `a` of degree below `deg f` has the
  inverse that spec/curves/binary's `Fe.inv` computes (`inv_spec`).
* `Field`: `frob k a = a^(2^k)` is a ring endomorphism; an irreducible `g` is
  prime (`Irreducible.dvd_of_dvd_clmul`); **Fermat's little theorem** in
  `F₂[x]/(g)`, `a^(2^deg g) ≡ a` (`Irreducible.fixed`), by multiplication
  permuting the nonzero residues; the `k` with `a^(2^k) ≡ a` for all `a`
  are closed under `gcd` (`Fixed.gcd`); and **Rabin's test**
  (`irreducible_of_rabin`), with any list of `q` that covers the proper
  divisors of `m`.
* `Check`: `rabinCheck f`, the test by evaluation on `Nat` bits (squarings
  modulo `f`, the primes dividing `m` by trial division, inverses by
  `euclid`), and its soundness (`irreducible_of_rabinCheck`).

`Gf2PolyCurves` (namespace `Spec.Gf2Poly.Curves`): the 19 reduction
polynomials of spec/curves/binary's named curves (`binaryReductionPolys`), each
irreducible by `rabinCheck` under `decide +kernel` (`irreducible_of_mem`).
The largest, `x^571 + x^10 + x^5 + x^2 + 1`, takes about a minute.
