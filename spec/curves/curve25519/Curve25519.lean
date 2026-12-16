module

/-!
# curve25519 and edwards25519

Sources:
- `p`: [RFC 7748 §4.1](https://www.rfc-editor.org/rfc/rfc7748#section-4.1) and
  [RFC 8032 §5.1](https://www.rfc-editor.org/rfc/rfc8032#section-5.1), Table 1
- `FieldElement`: `GF(p)` in [RFC 8032 §3](https://www.rfc-editor.org/rfc/rfc8032#section-3)
- `FieldElement.instInv`, `sqrtMinusOne`, `squareRoot?`:
  [RFC 8032 §5.1.1](https://www.rfc-editor.org/rfc/rfc8032#section-5.1.1)
- `order`, `Montgomery.basePoint`:
  [RFC 7748 §4.1](https://www.rfc-editor.org/rfc/rfc7748#section-4.1), with `V(P)` from
  [erratum 4730](https://www.rfc-editor.org/errata/eid4730)
- `Edwards25519.a`, `Edwards25519.d`, `Edwards25519.basePoint`:
  [RFC 8032 §5.1](https://www.rfc-editor.org/rfc/rfc8032#section-5.1), Table 1
- `Edwards25519.add`, `neutral`: the group law in
  [RFC 8032 §3](https://www.rfc-editor.org/rfc/rfc8032#section-3)
-/

namespace Spec.Curve25519

public def p : Nat := 2 ^ 255 - 19

public instance : NeZero p := ⟨by decide⟩

/-- `GF(p)`, a `def` and not `Fin p`, so that `/` is the field's division, not `Fin`'s. -/
@[expose] public def FieldElement : Type := Fin p

namespace FieldElement

public instance : Lean.Grind.CommRing FieldElement := inferInstanceAs (Lean.Grind.CommRing (Fin p))
public instance : DecidableEq FieldElement := inferInstanceAs (DecidableEq (Fin p))
public instance : NatCast FieldElement := Lean.Grind.Semiring.natCast
public instance : IntCast FieldElement := Lean.Grind.Ring.intCast

/-- The residue of `x`, below `p`. -/
public def val (x : FieldElement) : Nat := Fin.val (n := p) x

public instance : Inv FieldElement := ⟨fun x => x ^ (p - 2)⟩

public instance : Div FieldElement := ⟨fun a b => a * b⁻¹⟩

end FieldElement

public def sqrtMinusOne : FieldElement := 2 ^ ((p - 1) / 4)

/-- `none` is the case where `a` is not a square. -/
public def squareRoot? (a : FieldElement) : Option FieldElement :=
  let x := a ^ ((p + 3) / 8)
  if x ^ 2 = a then some x
  else if x ^ 2 = -a then some (sqrtMinusOne * x)
  else none

public def order : Nat := 2 ^ 252 + 0x14def9dea2f79cd65812631a5cf5d3ed

namespace Montgomery

/-- `(U(P), V(P))`. -/
public def basePoint : FieldElement × FieldElement :=
  (9, 43114425171068552920764898935933967039370386198203806730763910166200978582548)

end Montgomery

namespace Edwards25519

public def a : FieldElement := -1

public def d : FieldElement :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- `B`. -/
public def basePoint : FieldElement × FieldElement :=
  (15112221349535400772501151409588531511454012693041857206046113283949847762202,
    46316835694926478169428394003475163141307993866256225615783033603165251855960)

/-- `(x1, y1) + (x2, y2)`. -/
public def add (P Q : FieldElement × FieldElement) : FieldElement × FieldElement :=
  let (x1, y1) := P
  let (x2, y2) := Q
  ((x1 * y2 + x2 * y1) / (1 + d * x1 * x2 * y1 * y2),
    (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2))

public def neutral : FieldElement × FieldElement := (0, 1)

end Edwards25519

end Spec.Curve25519
