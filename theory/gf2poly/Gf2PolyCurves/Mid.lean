module

public import Gf2Poly.Check

@[expose] public section

/-!
# Rabin's test on the reduction polynomials of degree 272 to 304

Each `rabinCheck` runs in the kernel (`decide +kernel`).
-/

namespace Spec.Gf2Poly.Curves

/-- `x^272 + x^56 + x^3 + x + 1`: c2pnb272w1. -/
def x272 : Nat := 2 ^ 272 + 2 ^ 56 + 2 ^ 3 + 2 ^ 1 + 1

theorem irreducible_x272 : Irreducible x272 :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^283 + x^12 + x^7 + x^5 + 1`: sect283k1, sect283r1. -/
def x283 : Nat := 2 ^ 283 + 2 ^ 12 + 2 ^ 7 + 2 ^ 5 + 1

theorem irreducible_x283 : Irreducible x283 :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^304 + x^11 + x^2 + x + 1`: c2pnb304w1. -/
def x304 : Nat := 2 ^ 304 + 2 ^ 11 + 2 ^ 2 + 2 ^ 1 + 1

theorem irreducible_x304 : Irreducible x304 :=
  irreducible_of_rabinCheck (by decide +kernel)

end Spec.Gf2Poly.Curves
