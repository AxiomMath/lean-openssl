module

public import Gf2Poly.Check

@[expose] public section

/-!
# Rabin's test on the reduction polynomials of degree 113 to 239

Each `rabinCheck` runs in the kernel (`decide +kernel`).
-/

namespace Spec.Gf2Poly.Curves

/-- `x^113 + x^9 + 1`: sect113r1, sect113r2, wap-wsg-idm-ecid-wtls1. -/
def x113 : Nat := 2 ^ 113 + 2 ^ 9 + 1

theorem irreducible_x113 : Irreducible x113 :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^131 + x^8 + x^3 + x^2 + 1`: sect131r1, sect131r2. -/
def x131 : Nat := 2 ^ 131 + 2 ^ 8 + 2 ^ 3 + 2 ^ 2 + 1

theorem irreducible_x131 : Irreducible x131 :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^163 + x^7 + x^6 + x^3 + 1`: sect163k1, sect163r1, sect163r2. -/
def x163 : Nat := 2 ^ 163 + 2 ^ 7 + 2 ^ 6 + 2 ^ 3 + 1

theorem irreducible_x163 : Irreducible x163 :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^163 + x^8 + x^2 + x + 1`: c2pnb163v1, c2pnb163v2, c2pnb163v3. -/
def x163p : Nat := 2 ^ 163 + 2 ^ 8 + 2 ^ 2 + 2 ^ 1 + 1

theorem irreducible_x163p : Irreducible x163p :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^176 + x^43 + x^2 + x + 1`: c2pnb176w1. -/
def x176 : Nat := 2 ^ 176 + 2 ^ 43 + 2 ^ 2 + 2 ^ 1 + 1

theorem irreducible_x176 : Irreducible x176 :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^191 + x^9 + 1`: c2tnb191v1, c2tnb191v2, c2tnb191v3. -/
def x191 : Nat := 2 ^ 191 + 2 ^ 9 + 1

theorem irreducible_x191 : Irreducible x191 :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^193 + x^15 + 1`: sect193r1, sect193r2. -/
def x193 : Nat := 2 ^ 193 + 2 ^ 15 + 1

theorem irreducible_x193 : Irreducible x193 :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^208 + x^83 + x^2 + x + 1`: c2pnb208w1. -/
def x208 : Nat := 2 ^ 208 + 2 ^ 83 + 2 ^ 2 + 2 ^ 1 + 1

theorem irreducible_x208 : Irreducible x208 :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^233 + x^74 + 1`: sect233k1, sect233r1. -/
def x233 : Nat := 2 ^ 233 + 2 ^ 74 + 1

theorem irreducible_x233 : Irreducible x233 :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^239 + x^158 + 1`: sect239k1. -/
def x239 : Nat := 2 ^ 239 + 2 ^ 158 + 1

theorem irreducible_x239 : Irreducible x239 :=
  irreducible_of_rabinCheck (by decide +kernel)

/-- `x^239 + x^36 + 1`: c2tnb239v1, c2tnb239v2, c2tnb239v3. -/
def x239t : Nat := 2 ^ 239 + 2 ^ 36 + 1

theorem irreducible_x239t : Irreducible x239t :=
  irreducible_of_rabinCheck (by decide +kernel)

end Spec.Gf2Poly.Curves
