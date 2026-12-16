module

public import Gf2Poly.Check

@[expose] public section

/-!
# Rabin's test on the reduction polynomials of degree 409 and 431

`x^(2^m) mod f` is squared in pieces of at most 100 squarings, each its own declaration, so
that the kernel's memory for one is not held for the next (`frobMod_add`, `rabinCheck_of_frob`);
the rest of the test runs in the kernel (`decide +kernel`).
-/

namespace Spec.Gf2Poly.Curves

/-- `x^409 + x^87 + 1`: sect409k1, sect409r1. -/
def x409 : Nat := 2 ^ 409 + 2 ^ 87 + 1

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x409_frob0 :
    frobMod x409 100 0x2 =
      0xdea8d957349daedb264d9822faafb6a1e7e547f87aa502eba8de0e68eea4a8970af5ef2fd3094e208ad5d406b9f22e8133ae0c := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x409_frob1 :
    frobMod x409 100 0xdea8d957349daedb264d9822faafb6a1e7e547f87aa502eba8de0e68eea4a8970af5ef2fd3094e208ad5d406b9f22e8133ae0c =
      0x15d90dda72646e961e4ea268b5d49914983dcce785378a4d72d33cd5717b32c92e2766ffc304d046f8b4a21f7206cbc808a7c4c := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x409_frob2 :
    frobMod x409 100 0x15d90dda72646e961e4ea268b5d49914983dcce785378a4d72d33cd5717b32c92e2766ffc304d046f8b4a21f7206cbc808a7c4c =
      0x333652034d937b42caa81639d64cd67b52398b2ea42a77d562115dade51db286ed2de1bd321504f75d18f4eed92075dc60c2e := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x409_frob3 :
    frobMod x409 100 0x333652034d937b42caa81639d64cd67b52398b2ea42a77d562115dade51db286ed2de1bd321504f75d18f4eed92075dc60c2e =
      0x400000000000010200208000800824810010c1022000008000000089009248104108024282004081002008580144001000 := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x409_frob4 :
    frobMod x409 9 0x400000000000010200208000800824810010c1022000008000000089009248104108024282004081002008580144001000 =
      0x2 := by
  decide +kernel

theorem x409_frob : frobMod x409 x409.log2 2 = 2 := by
  rw [show x409.log2 = 9 + (100 + (100 + (100 + 100))) by decide +kernel, frobMod_add _ 9,
    frobMod_add _ 100, frobMod_add _ 100, frobMod_add _ 100, x409_frob0, x409_frob1, x409_frob2,
    x409_frob3, x409_frob4]

theorem irreducible_x409 : Irreducible x409 :=
  irreducible_of_rabinCheck (rabinCheck_of_frob x409_frob (by decide +kernel))

/-- `x^431 + x^120 + 1`: c2tnb431r1. -/
def x431 : Nat := 2 ^ 431 + 2 ^ 120 + 1

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x431_frob0 :
    frobMod x431 100 0x2 =
      0x8136d2883c30d76074f110a45340c9f8cf5b11dd7a6c0568983260f05aa48cf603324abb8fae534ca990ff2399932ae7eb99b9c91a3 := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x431_frob1 :
    frobMod x431 100 0x8136d2883c30d76074f110a45340c9f8cf5b11dd7a6c0568983260f05aa48cf603324abb8fae534ca990ff2399932ae7eb99b9c91a3 =
      0x64461d10f2f8077145a807dd4aba9a82df6854d1a68850d706b95e5b2721453210b78b69bf8f38317c3bc9774353f96620bff402a11b := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x431_frob2 :
    frobMod x431 100 0x64461d10f2f8077145a807dd4aba9a82df6854d1a68850d706b95e5b2721453210b78b69bf8f38317c3bc9774353f96620bff402a11b =
      0x25486556449331a9cd1f5db8210c82b6b3f54c4138c1dde11942a7407612ef0f49fb5dc978b74913acb31e083febf3840c05945f4eb1 := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x431_frob3 :
    frobMod x431 100 0x25486556449331a9cd1f5db8210c82b6b3f54c4138c1dde11942a7407612ef0f49fb5dc978b74913acb31e083febf3840c05945f4eb1 =
      0x584ec70f335ea7b53b6387ab7672cff27d95ffd576b9c2dcd0b82449c6169ff0d5c28a65b2f06f05d2d2fe5878665de01e7e4a5dc1df := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x431_frob4 :
    frobMod x431 31 0x584ec70f335ea7b53b6387ab7672cff27d95ffd576b9c2dcd0b82449c6169ff0d5c28a65b2f06f05d2d2fe5878665de01e7e4a5dc1df =
      0x2 := by
  decide +kernel

theorem x431_frob : frobMod x431 x431.log2 2 = 2 := by
  rw [show x431.log2 = 31 + (100 + (100 + (100 + 100))) by decide +kernel, frobMod_add _ 31,
    frobMod_add _ 100, frobMod_add _ 100, frobMod_add _ 100, x431_frob0, x431_frob1, x431_frob2,
    x431_frob3, x431_frob4]

theorem irreducible_x431 : Irreducible x431 :=
  irreducible_of_rabinCheck (rabinCheck_of_frob x431_frob (by decide +kernel))

end Spec.Gf2Poly.Curves
