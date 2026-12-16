module

public import Gf2Poly.Check

@[expose] public section

/-!
# Rabin's test on the reduction polynomials of degree 359 and 368

`x^(2^m) mod f` is squared in pieces of at most 100 squarings, each its own declaration, so
that the kernel's memory for one is not held for the next (`frobMod_add`, `rabinCheck_of_frob`);
the rest of the test runs in the kernel (`decide +kernel`).
-/

namespace Spec.Gf2Poly.Curves

/-- `x^359 + x^68 + 1`: c2tnb359v1. -/
def x359 : Nat := 2 ^ 359 + 2 ^ 68 + 1

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x359_frob0 :
    frobMod x359 100 0x2 =
      0x5dec27640940420764f0c1d6cc1b0ec6614c5a1e73bf0b17b34d2dfeb47c065dac4d0a11fb59c43df7efbc1a7e := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x359_frob1 :
    frobMod x359 100 0x5dec27640940420764f0c1d6cc1b0ec6614c5a1e73bf0b17b34d2dfeb47c065dac4d0a11fb59c43df7efbc1a7e =
      0x14cf12efcff44131277806fc529f207c598af547c5843d188a413995d01161fc4b8efef24bcd44f353bcb26b02 := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x359_frob2 :
    frobMod x359 100 0x14cf12efcff44131277806fc529f207c598af547c5843d188a413995d01161fc4b8efef24bcd44f353bcb26b02 =
      0x1ec6072428f5da83bc156defe13ccedee7ce739dfe6b2261b05f3a1652733712e9e80700d4951a0c3e579679cd := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x359_frob3 :
    frobMod x359 59 0x1ec6072428f5da83bc156defe13ccedee7ce739dfe6b2261b05f3a1652733712e9e80700d4951a0c3e579679cd =
      0x2 := by
  decide +kernel

theorem x359_frob : frobMod x359 x359.log2 2 = 2 := by
  rw [show x359.log2 = 59 + (100 + (100 + 100)) by decide +kernel, frobMod_add _ 59,
    frobMod_add _ 100, frobMod_add _ 100, x359_frob0, x359_frob1, x359_frob2, x359_frob3]

theorem irreducible_x359 : Irreducible x359 :=
  irreducible_of_rabinCheck (rabinCheck_of_frob x359_frob (by decide +kernel))

/-- `x^368 + x^85 + x^2 + x + 1`: c2pnb368w1. -/
def x368 : Nat := 2 ^ 368 + 2 ^ 85 + 2 ^ 2 + 2 ^ 1 + 1

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x368_frob0 :
    frobMod x368 100 0x2 =
      0xab1987c48b73d5f110e86deff84794cf7b0af8e77540a377838d1f3db7964f88d464a169a0382156d1c3cba26248 := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x368_frob1 :
    frobMod x368 100 0xab1987c48b73d5f110e86deff84794cf7b0af8e77540a377838d1f3db7964f88d464a169a0382156d1c3cba26248 =
      0x2d7fedd4aea53bfe41e437ef6a57150fbe7cbb46b827c1c6ce8090462915b368fde3c119a57bb522203b7a23299f := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x368_frob2 :
    frobMod x368 100 0x2d7fedd4aea53bfe41e437ef6a57150fbe7cbb46b827c1c6ce8090462915b368fde3c119a57bb522203b7a23299f =
      0xec9b853b0c49f2ca686d5af00f1a2c703ab567461a17b64e82e7f8555e115eba609ba750ad65786cfce8284ab2ab := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x368_frob3 :
    frobMod x368 68 0xec9b853b0c49f2ca686d5af00f1a2c703ab567461a17b64e82e7f8555e115eba609ba750ad65786cfce8284ab2ab =
      0x2 := by
  decide +kernel

theorem x368_frob : frobMod x368 x368.log2 2 = 2 := by
  rw [show x368.log2 = 68 + (100 + (100 + 100)) by decide +kernel, frobMod_add _ 68,
    frobMod_add _ 100, frobMod_add _ 100, x368_frob0, x368_frob1, x368_frob2, x368_frob3]

theorem irreducible_x368 : Irreducible x368 :=
  irreducible_of_rabinCheck (rabinCheck_of_frob x368_frob (by decide +kernel))

end Spec.Gf2Poly.Curves
