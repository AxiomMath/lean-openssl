module

public import IntegerEncoding
public import CeilDiv
public import BinaryCurves
public import Notation

/-!
# Points and public keys on elliptic curves over binary fields `F_2^m`

Sources: [SEC 1 v2.0][SEC 1] gives the
operations for every `m`. The named domain parameters and their sources are in `BinaryCurves.lean`.

The named curves use the irreducible reduction polynomials required by
[SEC 1 §2.1.2](https://www.secg.org/sec1-v2.pdf#page=10).

- `Fe.mul`, `Fe.instAdd_ecBinary`: polynomial-basis multiplication and addition in
  [SEC 1 §2.1.2](https://www.secg.org/sec1-v2.pdf#page=10)
- `Fe.inv`: `x⁻¹` and `a / b`, [SEC 1 §2.1.2](https://www.secg.org/sec1-v2.pdf#page=10), with the
  polynomial version of the extended Euclidean algorithm it names
- `Fe.sqrt`:
  [SP 800-186 Appendix E.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=59)
- `solveQuadratic`: a `z` with `z² + z = β`, as
  [SEC 1 §2.3.4](https://www.secg.org/sec1-v2.pdf#page=17) step 2.4.3 needs it; for odd `m` the
  half-trace of
  [SP 800-186 Appendix E.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=59)
- `BinaryCurve.fieldBytes`: `⌈m/8⌉`, the length of a field element in
  [SEC 1 §2.3.5](https://www.secg.org/sec1-v2.pdf#page=18)
- `Point`, `Point.add`: `P + Q`, [SEC 1 §2.2.2](https://www.secg.org/sec1-v2.pdf#page=13),
  rules 1–5, with `0` as `O`
- `Point.smul`: `k • P`, `kP` in [SEC 1 §2.2.2](https://www.secg.org/sec1-v2.pdf#page=13), by the
  double-and-add algorithm that [SEC 1 §2.2.1](https://www.secg.org/sec1-v2.pdf#page=12) names
- `onCurve`:
  [SP 800-186 Appendix D.1.4.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=55),
  steps 1–3
- `yBit`: `ỹ` of [SEC 1 §2.3.3](https://www.secg.org/sec1-v2.pdf#page=16) step 2.2.2
- `decodePublicKey`: the `ECPoint` of
  [RFC 5480 §2.2](https://www.rfc-editor.org/rfc/rfc5480#section-2.2), which makes the
  uncompressed form mandatory and the compressed form optional, as
  [SEC 1 §2.3.4](https://www.secg.org/sec1-v2.pdf#page=17) steps 1–3 convert it, with the
  conversion of [§2.3.6](https://www.secg.org/sec1-v2.pdf#page=19) (`onCurve` makes step 3.5)

[SEC 1]: https://www.secg.org/sec1-v2.pdf
-/

namespace Spec.EcBinary

open Spec.Modarith (bits os2ip)
open Spec.Notation

/-! ## The field `F_2^m` -/

/-- The product of two binary polynomials, each as the integer whose bit `i` is the coefficient
of `xⁱ`. -/
def clmul (u v : Nat) : Nat :=
  (List.range (bits v)).foldl (fun w i => if v.testBit i then w ^^^ (u <<< i) else w) 0

/-- The remainder of the binary polynomial `u` divided by `f`, of degree `m`: `u = h xᵐ + l`
leaves the same remainder as `h (f + xᵐ) + l`, whose degree is lower, as `xᵐ = f + (f + xᵐ)`. -/
public def polyMod (u f : Nat) : Nat := go (bits u) u
where
  go : Nat → Nat → Nat
    | 0, u => u
    | fuel + 1, u =>
      if u < 2 ^ f.log2 then u
      else go fuel (clmul (u >>> f.log2) (f ^^^ 2 ^ f.log2) ^^^ u % 2 ^ f.log2)

namespace Fe

variable {f : Nat}

public instance : Add (Fe f) := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩

public def mul (a b : Fe f) : Fe f := ⟨polyMod (clmul a.val b.val) f⟩

public instance : Mul (Fe f) := ⟨mul⟩

public instance : Pow (Fe f) Nat :=
  ⟨fun a k => match k with
    | 0 => 1
    | k + 1 => (List.replicate k a).foldl (· * ·) a⟩

/-- `g₁` once `u = 1`. Each step keeps `u = g₁ a` and `v = g₂ a` modulo `f`: it swaps `(u, g₁)`
and `(v, g₂)` if `deg u < deg v`, and else cancels the leading term of `u` with `v` times a power
of `x`. -/
def euclid : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, g₁, _ => g₁
  | fuel + 1, u, v, g₁, g₂ =>
    if u ≤ 1 then g₁
    else if u.log2 < v.log2 then euclid fuel v u g₂ g₁
    else
      let j := u.log2 - v.log2
      euclid fuel (u ^^^ (v <<< j)) v (g₁ ^^^ (g₂ <<< j)) g₂

/-- `a⁻¹`, or `0` if `a` has no inverse: Euclid's algorithm gives a candidate, kept only if it
is one. -/
public def inv (a : Fe f) : Fe f :=
  let y : Fe f := ⟨polyMod (euclid (4 * bits f) a.val f 1 0) f⟩
  if a * y = 1 then y else 0

public instance : Inv (Fe f) := ⟨inv⟩

public instance : Div (Fe f) := ⟨fun a b => a * b⁻¹⟩

/-- `a^(2^0), a^(2^1), …, a^(2^(k−1))`. -/
def squares : Nat → Fe f → List (Fe f)
  | 0, _ => []
  | k + 1, a => a :: squares k (a * a)

/-- `a^(2^0), a^(2^1), …, a^(2^(m−1))`. -/
def conjugates (a : Fe f) : List (Fe f) := squares f.log2 a

/-- `Tr(a) = a^(2^0) + … + a^(2^(m−1))`. -/
def trace (a : Fe f) : Fe f := (conjugates a).foldl (· + ·) 0

/-- The square root `a^(2^(m−1))`: `a` squared `m − 1` times. -/
def sqrt (a : Fe f) : Fe f := Nat.repeat (fun y => y * y) (f.log2 - 1) a

end Fe

/-- A `z` with `z² + z = β`, or `none` if there is none (the other one is `z + 1`).
For `τ` with `Tr(τ) = 1`, the candidate `z = Σ_k (τ^(2^0) + … + τ^(2^k)) β^(2^k)` has
`z² + z = β + Tr(β) τ`; it is kept only if it is a solution. For odd `m`, `τ = 1` and `z` is
the half-trace; for the even `m` here, `τ = x^(m−1)`. -/
def solveQuadratic {f : Nat} (β : Fe f) : Option (Fe f) := do
  let τ ← (1 :: (List.range f.log2).reverse.map fun i => (⟨2 ^ i⟩ : Fe f)).find? (Fe.trace · = 1)
  let (_, z) := ((Fe.conjugates τ).zip (Fe.conjugates β)).foldl
    (fun (sum, z) (t, b) => (sum + t, z + (sum + t) * b)) (0, 0)
  if z ^ 2 + z = β then some z else none

/-! ## The curve, and its points -/

public def BinaryCurve.m (c : BinaryCurve) : Nat := c.f.log2

public def BinaryCurve.fieldBytes (c : BinaryCurve) : Nat := ⌈c.m / 8⌉

public inductive Point (c : BinaryCurve) where
  /-- `O`, the point at infinity. -/
  | zero
  | some (x y : Fe c.f)
  deriving @[expose] DecidableEq, Repr

public def BinaryCurve.G (c : BinaryCurve) : Point c := .some c.gx c.gy

/-- `P ≠ O`, `x` and `y` have degree below `m`, and `y² + xy = x³ + ax² + b`. -/
public def onCurve (c : BinaryCurve) : Point c → Bool
  | .zero => false
  | .some x y => x.val < 2 ^ c.m && y.val < 2 ^ c.m && y ^ 2 + x * y = x ^ 3 + c.a * x ^ 2 + c.b

namespace Point

variable {c : BinaryCurve}

public instance : Zero (Point c) := ⟨.zero⟩

/-- Rule 3 also covers a point with `x = 0` added to itself. For `x₁ = x₂`, `x₁ + x₂ = 0`, and
`λ(x₁ + x₃) + x₃ + y₁` is rule 5's `x₁² + (λ + 1)x₃`. -/
public def add : Point c → Point c → Point c
  | .zero, Q => Q
  | P, .zero => P
  | .some x₁ y₁, .some x₂ y₂ =>
    if x₁ = x₂ ∧ (y₁ ≠ y₂ ∨ x₁ = 0) then .zero
    else
      let slope := if x₁ = x₂ then x₁ + y₁ / x₁ else (y₁ + y₂) / (x₁ + x₂)
      let x₃ := slope ^ 2 + slope + x₁ + x₂ + c.a
      .some x₃ (slope * (x₁ + x₃) + x₃ + y₁)

public instance : Add (Point c) := ⟨add⟩

/-- `P` added to `0` `k` times, by double-and-add on the bits of `k` from the most significant
one: the same for the points on the curve, which form a group. -/
public def smul (k : Nat) (P : Point c) : Point c :=
  (List.range (bits k)).reverse.foldl (fun Q i => if k.testBit i then Q + Q + P else Q + Q) 0

public instance : SMul Nat (Point c) := ⟨smul⟩

end Point

/-- The x-coordinate, or `none` for `O`. -/
public def Point.x {c : BinaryCurve} : Point c → Option (Fe c.f)
  | .zero => none
  | .some x _ => Option.some x

/-- The point with x-coordinate `x` whose `ỹ` is `t` (SEC 1 §2.3.4 steps 2.4.2–2.4.3). -/
def decompress (c : BinaryCurve) (x : Fe c.f) (t : Bool) : Option (Point c) :=
  -- OpenSSL deviates from SP 800-186 Appendix D.2.2 step 2.1.1: it accepts `ỹ = 1` for `x = 0`,
  -- as SEC 1 §2.3.4 step 2.4.2 does.
  if x = 0 then some (.some 0 (Fe.sqrt c.b))
  else do
    let z ← solveQuadratic (x + c.a + c.b / x ^ 2)
    let z := if z.val.testBit 0 = t then z else z + 1
    return .some x (x * z)

/-- `ỹ`: `0` if `x = 0`, else the constant term of `y / x`. -/
def yBit {c : BinaryCurve} (x y : Fe c.f) : Bool := if x = 0 then false else (y / x).val.testBit 0

/-- The point of the octets `bs`: `00` for `O`, `02 ‖ X` or `03 ‖ X`, `04 ‖ X ‖ Y`, or the hybrid
`06 ‖ X ‖ Y` or `07 ‖ X ‖ Y`; or `none` if they are not one of the curve. -/
public def decodePublicKey (c : BinaryCurve) (bs : List UInt8) : Option (Point c) :=
  -- OpenSSL deviates from RFC 5480 §2.2: it accepts `O` (SEC 1 §2.3.4 step 1), and the hybrid
  -- forms `06` and `07 ‖ X ‖ Y` of ANSI X9.62-1998, where the last bit of the first octet is `ỹ`.
  if bs = [0x00] then some 0
  else match bs with
  | w :: rest =>
    let x : Fe c.f := ⟨os2ip (rest.take c.fieldBytes)⟩
    let y : Fe c.f := ⟨os2ip (rest.drop c.fieldBytes)⟩
    if x.val < 2 ^ c.m then
      if (w == 0x02 || w == 0x03) && rest.length == c.fieldBytes then decompress c x (w == 0x03)
      else if (w == 0x04 || w == 0x06 || w == 0x07) && rest.length == 2 * c.fieldBytes
          && onCurve c (.some x y) && (w == 0x04 || yBit x y == (w == 0x07)) then
        some (.some x y)
      else none
    else none
  | [] => none

/-!
## OpenSSL's draws in decoding a point

`decodeDraws`: the private DRBG's draws of OpenSSL's decoding of a compressed point with `x ≠ 0`
(4.1.0 crypto/ec/ec2_oct.c:39-104): the blinding of the inversion of `x²` (crypto/bn/bn_gf2m.c:736-740,
`m` random bits, redrawn while they are `0`), then, for even `m` and `β = x + a + b/x² ≠ 0`, the
search for `z² + z = β` (crypto/bn/bn_gf2m.c:1041-1063: `ρ` of `m` random bits with the top one
set, redrawn while `Tr(ρ) = 0`, at most 50 times). Each draw is `BN_priv_rand_ex(·, m, …)`
(crypto/bn/bn_rand.c:25-97): `⌈m/8⌉` octets, the bits above `m` cleared.
-/

/-- The value `BN_priv_rand_ex(·, m, top, BOTTOM_ANY)` makes of the octets `bs`: the bits above
`m` cleared, and the top one set if `top`. -/
def drawValue (c : BinaryCurve) (top : Bool) (bs : List UInt8) : Nat :=
  let v := os2ip bs % 2 ^ c.m
  if top then v ||| 2 ^ (c.m - 1) else v

/-- The draws of decoding the point `bs`, `draw n` giving the private DRBG's next `n` octets, or
`none` where it fails; whether the draws let the decode go on (`false` where a draw fails or the
search runs out, `true` where nothing is drawn). -/
-- Unspecified in SEC 1 §2.3.4, which decompresses without randomness; OpenSSL's choice: it
-- blinds the inversion and searches at random for even `m`. OpenSSL 4.1.0 bn_gf2m.c:736-740: the
-- blinding is drawn until it is not zero, with no bound; the spec loops there (`loops`).
public def decodeDraws {M : Type → Type} [Monad M] (draw : Nat → M (Option (List UInt8)))
    (loops : {α : Type} → M α) (c : BinaryCurve) (bs : List UInt8) : M Bool :=
  match bs with
  | w :: rest =>
    if (w == 0x02 || w == 0x03) && rest.length == c.fieldBytes then
      let x : Fe c.f := ⟨os2ip rest⟩
      if decide (x.val < 2 ^ c.m) && x != 0 then do
        match ← blinding (2 ^ 64) with
        | none => pure false
        | some v =>
          -- `BN_GF2m_mod_inv_vartime` of the blinded `x²·v` (bn_gf2m.c:743-751) fails where it has no
          -- inverse modulo `f`, which a reducible `f` allows for `x²` or for the blinding `v`
          let t : Fe c.f := x ^ 2 * ⟨v⟩
          if t * t⁻¹ != 1 then pure false
          else if c.m % 2 == 0 && x + c.a + c.b / x ^ 2 != 0 then search 50 else pure true
      else pure true
    -- the hybrid forms `06 ‖ X ‖ Y`, `07 ‖ X ‖ Y`: `EC_POINT_oct2point` checks `ỹ` with one
    -- `BN_GF2m_mod_div(y, x)` (crypto/ec/ec2_oct.c:348-367), whose `BN_GF2m_mod_inv` of `x` blinds
    -- — one draw, before the parity and on-curve checks, so for any reduced `x ≠ 0`.
    else if (w == 0x06 || w == 0x07) && rest.length == 2 * c.fieldBytes then
      let x : Fe c.f := ⟨os2ip (rest.take c.fieldBytes)⟩
      -- `EC_POINT_oct2point` rejects `ỹ = y` with `BN_num_bits(y) > degree` *before* the
      -- `BN_GF2m_mod_div(y, x)` (crypto/ec/ec2_oct.c:344-347, then :360), so `y ≥ 2 ^ m` draws
      -- nothing even when `x ≠ 0`.
      if decide (x.val < 2 ^ c.m) && decide (os2ip (rest.drop c.fieldBytes) < 2 ^ c.m) && x != 0 then
        do
          match ← blinding (2 ^ 64) with
          | none => pure false
          | some v => let t : Fe c.f := x * ⟨v⟩; pure (t * t⁻¹ == 1)
      else pure true
    else pure true
  | [] => pure true
where
  /-- The inversion's blinding, redrawn while it is `0`; its value, or `none` where a draw fails. -/
  blinding : Nat → M (Option Nat)
    | 0 => loops
    | k + 1 => do
      match ← draw c.fieldBytes with
      | none => pure none
      | some bs =>
        let v := drawValue c false bs
        if v = 0 then blinding k else pure (some v)
  /-- The search's `ρ`, redrawn while `Tr(ρ) = 0`; whether one was found
  (`BN_GF2m_mod_solve_quad_arr` fails after `MAX_ITERATIONS`, bn_gf2m.c:1041-1063). -/
  search : Nat → M Bool
    | 0 => pure false
    | k + 1 => do
      match ← draw c.fieldBytes with
      | none => pure false
      | some bs => if Fe.trace (⟨drawValue c true bs⟩ : Fe c.f) = 0 then search k else pure true

end Spec.EcBinary
