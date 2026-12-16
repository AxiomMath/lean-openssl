module

public import Endian
public import Notation
public import Sha3
public import ZMod
import Ed448PrimeTheorems

/-!
# Ed448

Sources: [RFC 8032](https://www.rfc-editor.org/rfc/rfc8032), Ed448 only (`phflag = 0`, empty
context):
- `p`, `d`, `basePoint`, `order`: `L` in [§5.2](https://www.rfc-editor.org/rfc/rfc8032#section-5.2),
  Table 2
- `FieldElement`: `GF(p)` in [§3](https://www.rfc-editor.org/rfc/rfc8032#section-3), with
  `x⁻¹ = x^(p-2)` of [§5.2.1](https://www.rfc-editor.org/rfc/rfc8032#section-5.2.1)
- `Point`, `neutral`, `affine`: these and `P + Q` follow the projective coordinates and the addition formulas of
  [§5.2.4](https://www.rfc-editor.org/rfc/rfc8032#section-5.2.4), which are complete, so they
  also double
- `scalarMul`: `[n]P`, [§2](https://www.rfc-editor.org/rfc/rfc8032#section-2)
- `dom4`: [§2](https://www.rfc-editor.org/rfc/rfc8032#section-2)
- `H`: SHAKE256 of [§5.2](https://www.rfc-editor.org/rfc/rfc8032#section-5.2), Table 2, without
  `dom4`, which `signatureIsValid` adds
- `decode`: [§5.2.3](https://www.rfc-editor.org/rfc/rfc8032#section-5.2.3)
- `signatureIsValid`: [§5.2.7](https://www.rfc-editor.org/rfc/rfc8032#section-5.2.7), with
  `F = 0` and the empty context `C`, and `PH(M) = M`
-/

namespace Spec.Ed448

open Spec.Endian Spec.Notation
open Spec.PrimeField (PrimeModulus)

def p : Nat := 2 ^ 448 - 2 ^ 224 - 1

instance : PrimeModulus p := ⟨by unfold p; exact p448_prime⟩

abbrev FieldElement : Type := ZMod p

def d : FieldElement := -39081

/-- `L`. -/
def order : Nat := 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885

/-- `(X, Y, Z)`, the point `(X/Z, Y/Z)`. -/
abbrev Point : Type := FieldElement × FieldElement × FieldElement

def affine (P : Point) : FieldElement × FieldElement :=
  let (X, Y, Z) := P
  (X / Z, Y / Z)

def neutral : Point := (0, 1, 1)

/-- `B`, with the digits of Table 2 split in two. -/
def basePoint : Point :=
  (2245800402959243001876043340998960362467896416325641342461254616869 * 10 ^ 68
      + 50415467406032909029192869357953282578032075146446173674602635247710,
    2988192100784814926760179304439306734375440401540802420959282413723 * 10 ^ 68
      + 31506189835876003536878655418784733982303233503462500531545062832660,
    1)

def add (P Q : Point) : Point :=
  let (X1, Y1, Z1) := P
  let (X2, Y2, Z2) := Q
  let A := Z1 * Z2
  let B := A ^ 2
  let C := X1 * X2
  let D := Y1 * Y2
  let E := d * C * D
  let F := B - E
  let G := B + E
  let H := (X1 + Y1) * (X2 + Y2)
  (A * F * (H - C - D), A * G * (D - C), F * G)

instance : Add Point := ⟨add⟩

/-- `P` added to itself `n` times, by double-and-add on the bits of `n`. -/
def scalarMul (n : Nat) (P : Point) : Point :=
  if n = 0 then neutral
  else
    let Q := scalarMul (n / 2) P
    if n % 2 = 0 then Q + Q else Q + Q + P
termination_by n
decreasing_by omega

namespace PointNotation

/-- `[n]P`, with no space after `]`, which tells it from a list. -/
scoped syntax:max (name := scalarMulNotation) "[" term "]" noWs term:max : term

scoped macro_rules (kind := scalarMulNotation)
  | `([$n]$P) => `(Spec.Ed448.scalarMul $n $P)

end PointNotation

open PointNotation

/-- `"SigEd448" || octet(x) || octet(OLEN(y)) || y`, for a context `y` of at most 255 octets. -/
def dom4 (x : UInt8) (y : List UInt8) : List UInt8 :=
  "SigEd448".toUTF8.toList ‖ [x, y.length.toUInt8] ‖ y

/-- `SHAKE256(x, 114)`: 114 octets, 912 bits. -/
def H (x : List UInt8) : List UInt8 := Spec.Sha3.SHAKE256 x 912

def decode (s : Vector UInt8 57) : Option Point :=
  let n := leValue s.toList
  let x_0 := n / 2 ^ 455
  if p ≤ n % 2 ^ 455 then none
  else
    let y : FieldElement := ((n % 2 ^ 455 : Nat) : FieldElement)
    let u := y ^ 2 - 1
    let v := d * y ^ 2 - 1
    let x := u ^ 3 * v * (u ^ 5 * v ^ 3) ^ ((p - 3) / 4)
    if v * x ^ 2 ≠ u then none
    -- OpenSSL deviates from RFC 8032 §5.2.3 step 4: it refuses x = 0, with either sign bit.
    else if x = 0 then none
    else some (if x_0 ≠ x.val % 2 then -x else x, y, 1)

/-- Step 2 hashes the first half of the signature, the string that step 1 decodes to `R`. -/
public def signatureIsValid (A : Vector UInt8 57) (M : List UInt8) (signature : Vector UInt8 114) :
    Bool :=
  let S := leValue (signature.drop 57).toList
  -- Unspecified in RFC 8032 §5.2.7; OpenSSL's choice: it accepts a key `A` of order 4 (y = 0),
  -- for which `(R = [S]B, S)` verifies for every message.
  match decode (signature.take 57), decode A with
  | some R, some A' =>
    let k := leValue (H (dom4 0 [] ‖ (signature.take 57).toList ‖ A.toList ‖ M))
    -- RFC 8032 §5.2.7 step 3 gives this cofactored equation and permits an uncofactored check.
    decide (S < order) && decide (affine ([4]([S]basePoint)) = affine ([4]R + [4]([k]A')))
  | _, _ => false

end Spec.Ed448
