module

public import PrimeField

/-!
# The integers modulo `n`

Sources:
- `ZMod`: `+`, `-` and `*` on the integers modulo `n`. For a prime `n`, the field `F_p` of
  [SEC 1 v2.0 §2.1.1](https://www.secg.org/sec1-v2.pdf#page=9).
- `instInvOfPrimeModulus`: `x⁻¹ = x ^ (n − 2)` for a prime `n`,
  [NIST SP 800-186 Appendix E.4](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=60)

`PrimeModulus n` says that `n` is prime. It comes from `theory/primefield`, which needs no audit:
`inv_mul_cancel` in `ZModTheorems.lean` states what `⁻¹` gets from it.
-/

namespace Spec

open Spec.PrimeField (PrimeModulus)

/-- A `def`, not `Fin n`, so that `/` is the division of the field, not the one of `Fin`. -/
@[expose] public def ZMod (n : Nat) : Type := Fin n

namespace ZMod

variable {n : Nat}

public instance [NeZero n] : Lean.Grind.CommRing (ZMod n) :=
  inferInstanceAs (Lean.Grind.CommRing (Fin n))
public instance : DecidableEq (ZMod n) := inferInstanceAs (DecidableEq (Fin n))
public instance : Repr (ZMod n) := inferInstanceAs (Repr (Fin n))
public instance [NeZero n] : NatCast (ZMod n) := Lean.Grind.Semiring.natCast
public instance [NeZero n] : IntCast (ZMod n) := Lean.Grind.Ring.intCast

/-- The residue of `x`, in `[0, n − 1]`. -/
public def val (x : ZMod n) : Nat := Fin.val (n := n) x

/-- `0⁻¹ = 0`. -/
public instance [PrimeModulus n] : Inv (ZMod n) := ⟨fun x => x ^ (n - 2)⟩

public instance [PrimeModulus n] : Div (ZMod n) := ⟨fun a b => a * b⁻¹⟩

end ZMod

end Spec
