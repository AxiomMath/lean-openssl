# SPEC: elliptic-curve primality certificates

Authority: Atkin, Morain, *Elliptic curves and primality proving*, Math. Comp. 61 (1993),
Theorem 5.2 (Goldwasser–Kilian), with the trivial bound `#E(F_p) ≤ 2p + 1` in place of Hasse's.

This package is generic mathematics, from scratch (no Mathlib), on `theory/primefield`'s `GF p`
and Pocklington certificates and `theory/ecgroup`'s Weierstrass group law. It never imports a
spec.

* `Ecpp` (namespace `Spec.Ecpp`): one ECPP step, `IsPrime.of_ecpp`. `ecppCheck N q a x y` asks
  that `gcd(N, 6) = 1`, `(q − 1)² > 4N`, the discriminant of `y² = x³ + ax + b` (`b` read off
  `(x, y)`, `curveB`) be a unit modulo `N`, and that affine double-and-add modulo `N` (`mulN`,
  with checked inverses, `invN`) compute `[q](x, y) = O`. For a prime `p ∣ N`, a computation
  modulo `N` is one in `E(GF p)` (`addN_sound`, `mulN_sound`), so `(x, y)` has order `q` there,
  and its multiples give `q ≤ 2p + 1` (`le_of_order`, by the injective `code`). With `q` prime,
  `N` has no prime factor `p ≤ √N`.
* `EcppBinaryCurves`: the group orders `n` of the 17 named binary curves of spec/curves/binary with
  `n ≥ 2^223`, one module per curve (`EcppBinaryCurves.Sect571r1`, …, theorems `sect233k1_n_prime`
  … `c2tnb431r1_n_prime`), and together `binaryCurveOrders_prime`. Each is a chain of ECPP steps
  from PARI/GP's `primecert`, ending in a Pocklington certificate.
