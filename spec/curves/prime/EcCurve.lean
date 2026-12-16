module

public import IntegerEncoding
public import CeilDiv
public import PrimeCurves

/-!
# Elliptic curves over a prime field, and points as octet strings

Sources: [SEC 1 v2.0][SEC 1] and
[NIST SP 800-186][SP 800-186]:
- `Curve.fieldBytes`: `⌈(log2 p)/8⌉`, the length of a field element in
  [SEC 1 §2.3.5](https://www.secg.org/sec1-v2.pdf#page=18)
- `Point`, `Point.add`: `P + Q`, [SEC 1 §2.2.1](https://www.secg.org/sec1-v2.pdf#page=12),
  rules 1–5, with `0` as `O`
- `Point.smul`: `k • P`, `kP` in [SEC 1 §2.2.1](https://www.secg.org/sec1-v2.pdf#page=12)
- `onCurve`:
  [SP 800-186 Appendix D.1.1.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=53),
  steps 1 and 3 (step 2 holds for every `Point`)
- `Point.x`: `x.val` is `x̄` of
  [SP 800-186 Appendix F.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=61),
  for a prime field
- `decodePublicKey`: [SEC 1 §2.3.4](https://www.secg.org/sec1-v2.pdf#page=17) steps 3.1–3.4, with
  the range check of [§2.3.6](https://www.secg.org/sec1-v2.pdf#page=19) (`onCurve`
  makes step 3.5); [RFC 5480 §2.2](https://www.rfc-editor.org/rfc/rfc5480#section-2.2) makes
  this form mandatory and the compressed form optional
- `squareRoot?`: [SEC 1 §2.3.4](https://www.secg.org/sec1-v2.pdf#page=17) step 2.4.1

[SEC 1]: https://www.secg.org/sec1-v2.pdf
[SP 800-186]: https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf
-/

namespace Spec.Ecdsa

open Spec.Modarith (bits os2ip i2osp)
open Spec.Notation

/-- A prime `p > 2` is not a power of two, so `⌈log2 p⌉ = bits p`. -/
public def Curve.fieldBytes (c : Curve) : Nat := ⌈bits c.p / 8⌉

public inductive Point (c : Curve) where
  /-- `O`, the point at infinity. -/
  | zero
  | some (x y : ZMod c.p)
  deriving @[expose] DecidableEq, Repr

public def Curve.G (c : Curve) : Point c := .some c.gx c.gy

/-- `P ≠ O` and `y² = x³ + ax + b`. -/
public def onCurve (c : Curve) : Point c → Bool
  | .zero => false
  | .some x y => y ^ 2 = x ^ 3 + c.a * x + c.b

namespace Point

variable {c : Curve}

public instance : Zero (Point c) := ⟨.zero⟩

/-- Rule 3 also covers a point with `y = 0` added to itself. -/
public def add : Point c → Point c → Point c
  | .zero, Q => Q
  | P, .zero => P
  | .some x₁ y₁, .some x₂ y₂ =>
    if x₁ = x₂ ∧ (y₁ ≠ y₂ ∨ y₁ = 0) then .zero
    else
      let slope := if x₁ = x₂ then (3 * x₁ ^ 2 + c.a) / (2 * y₁) else (y₂ - y₁) / (x₂ - x₁)
      let x₃ := slope ^ 2 - x₁ - x₂
      .some x₃ (slope * (x₁ - x₃) - y₁)

public instance : Add (Point c) := ⟨add⟩

/-- `P` added to `0` `k` times. -/
public def smul : Nat → Point c → Point c
  | 0, _ => 0
  | k + 1, P => smul k P + P

public instance : SMul Nat (Point c) := ⟨smul⟩

public instance : SMul (ZMod c.n) (Point c) := ⟨fun k P => k.val • P⟩

end Point

/-- The x-coordinate, or `none` for `O`. -/
public def Point.x {c : Curve} : Point c → Option (ZMod c.p)
  | .zero => none
  | .some x _ => Option.some x

public def decodePublicKey (c : Curve) (bs : List UInt8) : Option (Point c) :=
  match bs with
  | w :: rest =>
    let x := os2ip (rest.take c.fieldBytes)
    let y := os2ip (rest.drop c.fieldBytes)
    if w == 0x04 && rest.length == 2 * c.fieldBytes && x < c.p && y < c.p then some (.some x y)
    else none
  | [] => none

/-- The square root of `α` that is `parity` (the `ỹ` of step 2.4.1) modulo 2, or `none`. -/
public def squareRoot? (c : Curve) (α : ZMod c.p) (parity : Nat) : Option (ZMod c.p) :=
  ((List.range c.p).find? fun (β : Nat) => (β : ZMod c.p) ^ 2 == α && β % 2 == parity).map Nat.cast

end Spec.Ecdsa
