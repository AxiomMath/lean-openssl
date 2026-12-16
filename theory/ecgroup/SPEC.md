# SPEC: the elliptic-curve group laws, over any field

Authority: **SEC 1 v2.0** §2.2.1 (the chord-and-tangent rule on
`y² = x³ + ax + b`); **RFC 8032** §5.1 and §5.1.4 (the twisted Edwards curve
`-x^2 + y^2 = 1 + d x^2 y^2` and its complete addition law), with Bernstein,
Birkner, Joye, Lange, Peters, *Twisted Edwards Curves* (2008), Theorem 3.3;
**RFC 7748** §4.1 (the birational map to the Montgomery curve) and §5 (the
x-only ladder), with Costello–Smith, *Montgomery curves and their arithmetic*.

This package is generic mathematics. It proves, from scratch (no Mathlib, Lean's `grind` for the ring identities), that
the points of an elliptic curve over **any** `Lean.Grind.Field` form an abelian
group, and what the x-only ladder computes in it. It knows nothing of P-256,
P-384 or `2^255 - 19`: the curve packages instantiate it with their prime
fields (`theory/primefield/PrimeField.lean`'s `GF p`) and constants, and link
it to their implementations.

* `EcGroupWeierstrass` (namespace `Spec.EcGroup.Weierstrass`): the short
  Weierstrass group law over a field with `2 ≠ 0`, `3 ≠ 0` and
  `4a³ + 27b² ≠ 0` (`WeierstrassCurve`). `neg`, `dbl` and `add` are written
  like spec/signature/ecdsa's `add` and `double`. Closure
  (`onCurve_add`), commutativity, neutral element and inverses, cancellation
  (`add_neg_cancel`), **associativity** (`add_assoc`, through one parabola
  through the three points, `add_add_of_parabola`), and the laws of `[n]P`
  (`smul_add`, `smul_mul`, `smul_neg`, `smul_mod_of_smul_eq_zero`,
  `smul_comm`). Used by `spec/signature/ecdsa` (`EcdsaTheorems`).
* `EcGroupEdwards` (namespace `Spec.EcGroup.Edwards`): the twisted Edwards
  group law over a field in which `-1` is a square, `d` is not and `2 ≠ 0`
  (`EdwardsCurve`). Completeness (`denoms_ne_zero`), commutativity, neutral
  element `(0, 1)` and inverse `(-x, y)`, **associativity** (`add_assoc`, a
  polynomial identity checked by `grind` against an explicit certificate in
  the three curve equations), and the laws of `[n]P`. Used by `spec/signature/ed25519`
  (`Ed25519Theorems`) and, through `EcGroupMont`, by `spec/key-exchange/x25519`.
* `EcGroupEdwardsU` (namespace `Spec.EcGroup.UEdwards`): the same for the Edwards curve
  `x^2 + y^2 = 1 + d x^2 y^2` (`a = 1`, RFC 8032 §5.2's edwards448), over a field in which `d`
  is not a square and `2 ≠ 0` (`UEdwardsCurve`; `-1` need not be a square): completeness,
  the group laws, associativity (its own certificate), and the laws of `[n]P`.
* `EcGroupMont` (namespace `Spec.EcGroup.Mont`): RFC 7748 §5's x-only
  ladder over any field carrying an `EdwardsCurve`, a point read through its
  u-coordinate `u = (1 + y) / (1 - y)` (`uOf`). `xDbl` computes `[2]P`
  (`urep_dbl`), `xAdd` computes `P + Q` from the u-coordinate of `P - Q`
  (`urep_add`), the ladder invariant (`lstepBit_inv`, `lloop_inv`) gives
  **`lladder_eq`**: the ladder on `u(P)` returns `u([k mod 2^n]P)` for every
  point `P` and scalar `k` (`u = 0` separately, `lladder_zero`), and every
  point of the Montgomery curve comes from an Edwards point
  (`exists_point_of_mont`). Used by `spec/key-exchange/x25519` (`X25519LadderTheorems`).
* `EcGroupOrder` (namespace `Spec.EcGroup.Order`): orders in a finite commutative group given by
  plain functions `add`, `zero`, `neg`, `smul` and their laws (`Laws`), so that any of the point
  types above can use it. **Lagrange** from a list of the points (`smul_length_eq_zero`: `l`
  lists every point once, so `[#l]P = O`), a bound on the number of points from an injective
  code (`length_le_of_injective`), and orders dividing (`dvd_of_smul_eq_zero` for a prime order,
  `dvd_of_smul_ne_zero`).

* `EcGroupBinary` (namespace `Spec.EcGroup.Binary`): the group law of an ordinary binary curve
  `y² + xy = x³ + ax² + b` over a field of characteristic `2` with `b ≠ 0` (`CharTwoCurve`), SEC 1
  §2.2.2's rules written like spec/curves/binary's `add`. Closure, commutativity, neutral element and
  inverses `(x, x + y)`, cancellation, **associativity** (`add_assoc`, through the parabola
  `y = q(x)` through the three points, whose quartic `q² + xq + x³ + ax² + b` has leading
  coefficient `c2²`), doubling (`add_self_x`), and the laws of `[n]P`.

All of them are default targets: they build in seconds, so `make build` checks
them even though only the round-trip theorems of the curve packages use them. No
dependencies, no ABI, no exports and no contract checker.
