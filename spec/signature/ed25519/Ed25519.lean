module

public import Curve25519
public import Curve25519Theorems
public import Endian
public import Notation
public import Sha2
public import X25519
import all Curve25519

/-!
# Ed25519

Sources: [RFC 8032](https://www.rfc-editor.org/rfc/rfc8032), Ed25519 only (no context, no
prehash):
- `PointNotation.instAddPoint`: `P + Q`, the group law of [§3](https://www.rfc-editor.org/rfc/rfc8032#section-3),
  `Edwards25519.add`
- `scalarMul`: `[n]P`, [§2](https://www.rfc-editor.org/rfc/rfc8032#section-2)
- `H`: [§5.1](https://www.rfc-editor.org/rfc/rfc8032#section-5.1), Table 1, where `dom2` is empty
- `encode`: [§5.1.2](https://www.rfc-editor.org/rfc/rfc8032#section-5.1.2)
- `decode`: [§5.1.3](https://www.rfc-editor.org/rfc/rfc8032#section-5.1.3), with the square root
  of [§5.1.1](https://www.rfc-editor.org/rfc/rfc8032#section-5.1.1)
- `signatureIsValid`: [§5.1.7](https://www.rfc-editor.org/rfc/rfc8032#section-5.1.7)
  and the sample verifier in [§6](https://www.rfc-editor.org/rfc/rfc8032#section-6)
-/

namespace Spec.Ed25519

open Spec.Curve25519 Spec.Endian Spec.Notation

public abbrev Point : Type := FieldElement × FieldElement

namespace PointNotation

public scoped instance : Add Point := ⟨Edwards25519.add⟩

end PointNotation

open PointNotation

/-- `P` added to itself `n` times, by double-and-add on the bits of `n`. -/
public def scalarMul (n : Nat) (P : Point) : Point :=
  if n = 0 then Edwards25519.neutral
  else
    let Q := scalarMul (n / 2) P
    if n % 2 = 0 then Q + Q else Q + Q + P
termination_by n
decreasing_by omega

namespace PointNotation

/-- `[n]P`, with no space after `]`, which tells it from a list. -/
scoped syntax:max (name := scalarMulNotation) "[" term "]" noWs term:max : term

scoped macro_rules (kind := scalarMulNotation)
  | `([$n]$P) => `(Spec.Ed25519.scalarMul $n $P)

end PointNotation

public def H (x : List UInt8) : Vector UInt8 64 := Spec.Sha2.sha512 x

public def encode (P : Point) : Vector UInt8 32 :=
  let (x, y) := P
  ⟨(leFixedBytes 32 ⟨y.val + x.val % 2 * 2 ^ 255, by
      have := y.val_lt; unfold p at this; simp only [UInt8.size]; omega⟩).toArray,
    by rw [List.size_toArray, length_leFixedBytes]⟩

/-- With `strict` false, steps 1 and 4 do not fail: `y` is taken modulo `p`, and `x = 0` is
kept. -/
public def decode (s : Vector UInt8 32) (strict : Bool := true) : Option Point :=
  let n := leValue s.toList
  let x_0 := n / 2 ^ 255
  if strict ∧ p ≤ n % 2 ^ 255 then none
  else
    let y : FieldElement := ((n % 2 ^ 255 : Nat) : FieldElement)
    let u := y ^ 2 - 1
    let v := Edwards25519.d * y ^ 2 + 1
    match squareRoot? (u / v) with
    | none => none
    | some x =>
      if strict ∧ x = 0 ∧ x_0 = 1 then none
      else some (if x_0 ≠ x.val % 2 then -x else x, y)

/-- Step 2 hashes the first half of the signature, the string that step 1 decodes to `R`. -/
public def signatureIsValid (A : Vector UInt8 32) (M : List UInt8) (signature : Vector UInt8 64) :
    Bool :=
  let S := leValue (signature.drop 32).toList
  -- OpenSSL deviates from RFC 8032 §5.1.3: it decodes `A` without the checks of steps 1 and 4.
  -- Unspecified in RFC 8032 §5.1.7; OpenSSL's choice: it accepts a key `A` of small order, such as
  -- the identity, for which `(R = [S]B, S)` verifies for every message.
  match decode (signature.take 32), decode A (strict := false) with
  | some R, some A' =>
    let k := leValue (H ((signature.take 32).toList ‖ A.toList ‖ M)).toList
    -- OpenSSL deviates from RFC 8032 §5.1.7 step 3: like the sample verifier of §6, it checks
    -- `[S]B = R + [k mod L]A'`, which rejects some valid signatures when `A'` is outside the
    -- subgroup of order L, and accepts no others.
    decide (S < order) && decide ([S]Edwards25519.basePoint = R + [k % order]A')
  | _, _ => false

end Spec.Ed25519
