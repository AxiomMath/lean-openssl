module

public import Ecdsa

/-!
# OpenSSL's draws in verifying an ECDSA signature on a prime curve

Sources: [FIPS 186-5 §6.4.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf#page=34),
which verifies without randomness.

In the modeled `no-asm` build, OpenSSL uses generic prime-curve arithmetic. The projective coordinates
of `u₁G + u₂Q` determine which inversions draw private random bytes (crypto/ec/ecdsa_ossl.c:526-534).
-/

namespace Spec.Ecdsa

open Spec.Modarith (bits os2ip)

section
variable {M : Type → Type} [Monad M] (draw : Nat → M (Option (List UInt8)))
  (loops : {α : Type} → M α) {c : Curve}

/-! ## Jacobian coordinates -/

/-- A point `(X/Z², Y/Z³)`, or `O` where `Z = 0`. -/
structure Jacobian (c : Curve) where
  X : ZMod c.p
  Y : ZMod c.p
  Z : ZMod c.p

/-- `(x, y, 1)`, and `O` as `(0, 0, 0)`. -/
def Jacobian.ofPoint : Point c → Jacobian c
  | .zero => ⟨0, 0, 0⟩
  | .some x y => ⟨x, y, 1⟩

-- Unspecified in FIPS 186-5 §6.4.2; OpenSSL's choice of the formulas
-- (crypto/ec/ecp_smpl.c:797-937).
def Jacobian.double (P : Jacobian c) : Jacobian c :=
  if P.Z = 0 then P
  else
    let m := 3 * P.X ^ 2 + c.a * P.Z ^ 4
    let s := 4 * P.X * P.Y ^ 2
    let x := m ^ 2 - 2 * s
    ⟨x, m * (s - x) - 8 * P.Y ^ 4, 2 * P.Y * P.Z⟩

-- Unspecified in FIPS 186-5 §6.4.2; OpenSSL's choice of the formulas
-- (crypto/ec/ecp_smpl.c:612-795).
def Jacobian.add (P Q : Jacobian c) : Jacobian c :=
  if P.Z = 0 then Q
  else if Q.Z = 0 then P
  else
    let u1 := P.X * Q.Z ^ 2
    let s1 := P.Y * Q.Z ^ 3
    let u2 := Q.X * P.Z ^ 2
    let s2 := Q.Y * P.Z ^ 3
    let h := u1 - u2
    let r := s1 - s2
    if h = 0 then (if r = 0 then P.double else { P with Z := 0 })
    else
      let x := r ^ 2 - h ^ 2 * (u1 + u2)
      ⟨x, (r * (h ^ 2 * (u1 + u2) - 2 * x) - (s1 + s2) * h ^ 3) / 2, P.Z * Q.Z * h⟩

-- Unspecified in FIPS 186-5 §6.4.2; OpenSSL's choice (crypto/ec/ecp_smpl.c:939-946).
def Jacobian.neg (P : Jacobian c) : Jacobian c :=
  if P.Z = 0 ∨ P.Y = 0 then P else { P with Y := -P.Y }

/-! ## The draws -/

/-- A number below `p` from the private DRBG: `none` where a draw fails, or after 100 draws. -/
-- Unspecified in FIPS 186-5 §6.4.2; OpenSSL's choice (crypto/bn/bn_rand.c:150-208).
def belowDraw (p : Nat) : M (Option Nat) := go 100
where
  go : Nat → M (Option Nat)
    | 0 => pure none
    | k + 1 => do
      let n := bits p
      let long := !p.testBit (n - 2) && !p.testBit (n - 3)
      let n' := if long then n + 1 else n
      match ← draw ((n' + 7) / 8) with
      | none => pure none
      | some bs =>
        let v := os2ip bs % 2 ^ n'
        let v := if long && p ≤ v then (if p ≤ v - p then v - p - p else v - p) else v
        if k = 0 then pure none else if v < p then pure (some v) else go k

/-- A blinding value: `belowDraw c.p`, drawn again while it is `0`. -/
-- Unspecified in FIPS 186-5 §6.4.2; OpenSSL's choice (crypto/ec/ecp_smpl.c:1395-1398 and
-- :1450-1458). The loop has no bound; the spec loops after `2^64` zeros.
def blinding : Nat → M (Option (ZMod c.p))
  | 0 => Empty.elim <$> (loops : M Empty)
  | k + 1 => do
    match ← belowDraw draw c.p with
    | none => pure none
    | some e => if e = 0 then blinding k else pure (some (e : ZMod c.p))

/-- The NIST primes. -/
def nistPrimes : List Nat := [p192.p, p224.p, p256.p, p384.p, p521.p]

/-- The draws of inverting an element that is not `0`, and whether the inversion succeeds. -/
-- Unspecified in FIPS 186-5 §6.4.2; OpenSSL's choice (crypto/ec/ec_cvt.c:51-55,
-- crypto/ec/ecp_smpl.c:1380-1419): only inversion modulo a NIST prime is blinded.
def inversionDraws : M Bool :=
  if nistPrimes.contains c.p then return (← blinding draw loops (c := c) (2 ^ 64)).isSome
  else pure true

/-- The digits of `k` in OpenSSL's modified width-`(w+1)` NAF, the lowest first. -/
-- Unspecified in FIPS 186-5 §6.4.2; OpenSSL's choice (crypto/bn/bn_intern.c:23-115).
def wnaf (k w : Nat) : List Int :=
  if k = 0 then [0] else go (bits k + 2) 0 ((k % 2 ^ (w + 1) : Nat) : Int)
where
  go : Nat → Nat → Int → List Int
    | 0, _, _ => []
    | fuel + 1, j, window =>
      if window = 0 ∧ bits k ≤ j + w + 1 then []
      else
        let d : Int :=
          if window % 2 = 0 then 0
          else if window < 2 ^ w then window
          else if bits k ≤ j + w + 1 then window % 2 ^ w
          else window - 2 ^ (w + 1)
        d :: go fuel (j + 1) ((window - d) / 2 + if k.testBit (j + 1 + w) then 2 ^ w else 0)

/-- `u₁G + u₂Q` as OpenSSL computes it, with its draws; `none` where an inversion fails. -/
-- Unspecified in FIPS 186-5 §6.4.2; OpenSSL's choice (crypto/ec/ec_mult.c:426-830):
-- normalize the table of multiples, then blind the first addend if a blinding value is available.
def mulDraws (u1 : Nat) (Q : Point c) (u2 : Nat) : M (Option (Jacobian c)) := do
  let window (b : Nat) : Nat :=
    if 2000 ≤ b then 6 else if 800 ≤ b then 5 else if 300 ≤ b then 4 else if 70 ≤ b then 3
    else if 20 ≤ b then 2 else 1
  let terms := [(u2, Q), (u1, c.G)].map fun (k, P) => (wnaf k (window (bits k)), P)
  if !(← inversionDraws draw loops (c := c)) then return none
  let addDigit (sum : Option (Jacobian c) × Bool) (d : Int) (P : Point c) :
      M (Option (Jacobian c) × Bool) := do
    if d = 0 then return sum
    let (S, negated) :=
      if decide (d < 0) != sum.2 then (sum.1.map Jacobian.neg, !sum.2) else sum
    let T := Jacobian.ofPoint (d.natAbs • P)
    match S with
    | some S => return (some (S.add T), negated)
    | none =>
      match ← blinding draw loops (c := c) (2 ^ 64) with
      | some l => return (some ⟨l ^ 2 * T.X, l ^ 3 * T.Y, l * T.Z⟩, negated)
      | none => return (some T, negated)
  let length := (terms.map (·.1.length)).foldl max 0
  let sum ← (List.range length).reverse.foldlM (fun sum i =>
      terms.foldlM (fun sum (ds, P) => addDigit sum (ds.getD i 0) P)
        (sum.1.map Jacobian.double, sum.2)) (none, false)
  match sum with
  | (none, _) => return some ⟨0, 0, 0⟩
  | (some S, negated) => return some (if negated then S.neg else S)

/-- The affine x-coordinate of `u₁G + u₂Q`, including the final blinded inversion. -/
-- Unspecified in FIPS 186-5 §6.4.2; OpenSSL's choice (crypto/ec/ecp_smpl.c:500-610).
def openSslX (Q : Point c) (u₁ u₂ : ZMod c.n) : M (Option (ZMod c.p)) := do
  let some R ← mulDraws draw loops u₁.val Q u₂.val | return none
  if R.Z = 0 then return none
  if R.Z = 1 then return some R.X
  if !(← inversionDraws draw loops (c := c)) then return none
  return some (R.X / R.Z ^ 2)

/-- Verify a DER-encoded signature with OpenSSL's private random draws. -/
public def verifyOpenSsl : Verifier M := fun H c Q =>
  verifyDerWith H c Q (openSslX draw loops Q)

end

end Spec.Ecdsa
