module

public import Gf2Poly.Check

@[expose] public section

/-!
# Rabin's test on the reduction polynomials of degree 571

`x^(2^m) mod f` is squared in pieces of at most 100 squarings, each its own declaration, so
that the kernel's memory for one is not held for the next (`frobMod_add`, `rabinCheck_of_frob`);
the rest of the test runs in the kernel (`decide +kernel`).
-/

namespace Spec.Gf2Poly.Curves

/-- `x^571 + x^10 + x^5 + x^2 + 1`: sect571k1, sect571r1. -/
def x571 : Nat := 2 ^ 571 + 2 ^ 10 + 2 ^ 5 + 2 ^ 2 + 1

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x571_frob0 :
    frobMod x571 100 0x2 =
      0x6b24e78e893a3e7833a85ded6b0ac8c72ab66de466007cfc3e1875ebce0c49ecd779fbd80c6f2f290ca288a043e6740ce8c36442cc9eafa4d5bad1ce5fd1354a456c33d174e114e := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x571_frob1 :
    frobMod x571 100 0x6b24e78e893a3e7833a85ded6b0ac8c72ab66de466007cfc3e1875ebce0c49ecd779fbd80c6f2f290ca288a043e6740ce8c36442cc9eafa4d5bad1ce5fd1354a456c33d174e114e =
      0x5c9e6888d563082de645929ed149bdd3340300709f30be59715cd579ef47e66cadfdfaef757127afacd2867cb9923d0b999007dd20b6b9f880856491ebd8d930a540b328bf87724 := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x571_frob2 :
    frobMod x571 100 0x5c9e6888d563082de645929ed149bdd3340300709f30be59715cd579ef47e66cadfdfaef757127afacd2867cb9923d0b999007dd20b6b9f880856491ebd8d930a540b328bf87724 =
      0x6b3f772b8da1f6231e65051f4eefd44abba0da90a8a367615e963fe0d1995db59daeeec9f8e3f3971e78b6149989557b6c8b4d31e9641accc53231e5f9f03759a1310c7ac72a780 := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x571_frob3 :
    frobMod x571 100 0x6b3f772b8da1f6231e65051f4eefd44abba0da90a8a367615e963fe0d1995db59daeeec9f8e3f3971e78b6149989557b6c8b4d31e9641accc53231e5f9f03759a1310c7ac72a780 =
      0x6e71fcb1751a8aae654c403ed7feb91962121a9ab12608b2c916b14b625317506fcdb9b3b1cadbdf01598b57a4e64c02c304d4a2fa5714b10d09a1f552812565b8d20502469fb5c := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x571_frob4 :
    frobMod x571 100 0x6e71fcb1751a8aae654c403ed7feb91962121a9ab12608b2c916b14b625317506fcdb9b3b1cadbdf01598b57a4e64c02c304d4a2fa5714b10d09a1f552812565b8d20502469fb5c =
      0x116c4d53344e401b6a8e53002650f38983e7d4d741230f4876ee9101bea36403db29f42888a8711035410b1dad008455f6f741a4c9b2606e4e05d156965b26dc4837767ba254b5d := by
  decide +kernel

-- The kernel's evaluation of `frobMod` nests one call per squaring.
set_option maxRecDepth 100000 in
theorem x571_frob5 :
    frobMod x571 71 0x116c4d53344e401b6a8e53002650f38983e7d4d741230f4876ee9101bea36403db29f42888a8711035410b1dad008455f6f741a4c9b2606e4e05d156965b26dc4837767ba254b5d =
      0x2 := by
  decide +kernel

theorem x571_frob : frobMod x571 x571.log2 2 = 2 := by
  rw [show x571.log2 = 71 + (100 + (100 + (100 + (100 + 100)))) by decide +kernel, frobMod_add _ 71,
    frobMod_add _ 100, frobMod_add _ 100, frobMod_add _ 100, frobMod_add _ 100, x571_frob0,
    x571_frob1, x571_frob2, x571_frob3, x571_frob4, x571_frob5]

theorem irreducible_x571 : Irreducible x571 :=
  irreducible_of_rabinCheck (rabinCheck_of_frob x571_frob (by decide +kernel))

end Spec.Gf2Poly.Curves
