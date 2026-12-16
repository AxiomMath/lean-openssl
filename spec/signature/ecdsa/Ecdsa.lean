module

public import EcCurve
public import HashFunction
public import Asn1
-- Its `@[csimp]` lemmas make compiled code run `k • P` as double-and-add, and it is `public`
-- because the editor also loads the private imports of the modules that a file imports.
public import EcCurveTheorems

/-!
# ECDSA verification, and its use in X.509 and TLS

Sources:
- `verifyWith`, `verify`: [FIPS 186-5 §6.4.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf#page=34).
  The hash value `H` is an input.
- `oidEcPublicKey`: [RFC 5480 §2.1.1](https://www.rfc-editor.org/rfc/rfc5480#section-2.1.1)
- `decodePoint`: the `ECPoint` of
  [RFC 5480 §2.2](https://www.rfc-editor.org/rfc/rfc5480#section-2.2), as
  [SEC 1 v2.0 §2.3.4](https://www.secg.org/sec1-v2.pdf#page=17) steps 1 to 3 convert it for a prime
  field
- `encodeSigValue`, `decodeSigValue`: the DER-encoded `ECDSA-Sig-Value` of
  [RFC 9846 §4.3.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.3)
- `verifyDer`: [FIPS 186-5 §6.4.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf#page=34)
  with step 2 (`H = Hash(M')`), on an `ECDSA-Sig-Value`
-/

namespace Spec.Ecdsa

open Spec.Modarith (i2osp bits os2ip)
export Spec.Modarith (bits2int)
open Spec.Notation

/-! ## Verifying -/

public def inRange (c : Curve) (x : Nat) : Bool := 1 ≤ x && x ≤ c.n - 1

/-- FIPS 186-5 §6.4.2, with step 5 supplied by `computeX`: the x-coordinate of `u₁G + u₂Q`. -/
def verifyWith {M : Type → Type} [Monad M] {Hash : HashFunction} (c : Curve) (Q : Point c)
    (computeX : ZMod c.n → ZMod c.n → M (Option (ZMod c.p)))
    (r s : Nat) (H : Hash.Digest) : M Bool := do
  if !(inRange c r && inRange c s) then return false
  let e : ZMod c.n := bits2int (bits c.n) H.toList
  let w := (s : ZMod c.n)⁻¹
  let x ← computeX (e * w) (r * w)
  -- OpenSSL deviates from SEC 1 §3.2.2.1 step 4: it accepts a key `Q` outside the subgroup of
  -- order `n` on a curve whose cofactor is not 1.
  return onCurve c Q && x.any fun xR => (xR.val : ZMod c.n) == r

def standardX (c : Curve) (Q : Point c) (u₁ u₂ : ZMod c.n) : Option (ZMod c.p) :=
  -- The pure calculation can reject an invalid key before multiplying it.
  if onCurve c Q then (u₁ • c.G + u₂ • Q).x else none

def verify {Hash : HashFunction} (c : Curve) (Q : Point c) (r s : Nat) (H : Hash.Digest) : Bool :=
  verifyWith (M := Id) c Q (standardX c Q) r s H

/-! ## X.509 and TLS: public keys and signatures in DER -/

/-- `id-ecPublicKey`, as contents octets. -/
public def oidEcPublicKey : List UInt8 := [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01]

/-- The point of the octets `bs`, or `none` if they are not one of the curve. -/
public def decodePoint (c : Curve) (bs : List UInt8) : Option (Point c) :=
  -- OpenSSL deviates from RFC 5480 §2.2: it accepts `O` (SEC 1 §2.3.4 step 1), and the hybrid
  -- form `06` or `07 ‖ X ‖ Y` of ANSI X9.62, where the last bit of the first octet is that of `Y`.
  if bs = [0x00] then some 0
  else match bs with
  | w :: X =>
    if (w == 0x02 || w == 0x03) && X.length == c.fieldBytes && os2ip X < c.p then
      let x : ZMod c.p := os2ip X
      (squareRoot? c (x ^ 3 + c.a * x + c.b) (w.toNat % 2)).map (.some x)
    else
      match decodePublicKey c (0x04 :: X) with
      | some (.some x y) =>
        if onCurve c (.some x y) &&
            (w == 0x04 || (w == 0x06 || w == 0x07) && y.val % 2 == w.toNat % 2) then
          some (.some x y)
        else none
      | _ => none
  | [] => none

/-- `(r, s)` as a DER-encoded `ECDSA-Sig-Value`. -/
public def encodeSigValue (r s : Nat) : Option (List UInt8) :=
  let t := Spec.Asn1.Tlv.sequence [Spec.Asn1.intTlv r, Spec.Asn1.intTlv s]
  if t.contents.length < UInt8.size ^ Spec.Asn1.maxLengthOctets then some t.encode else none

public def decodeSigValue (bs : List UInt8) : Option (Nat × Nat) :=
  match Spec.Asn1.readTlv bs with
  | some (t, []) =>
    match (Spec.Asn1.sequence? t).map (·.map Spec.Asn1.int?) with
    | some [some r, some s] => if 0 ≤ r ∧ 0 ≤ s then some (r.toNat, s.toNat) else none
    | _ => none
  | _ => none

/-- Verify a DER-encoded signature using the supplied point calculation. -/
public def verifyDerWith {M : Type → Type} [Monad M] (H : HashFunction) (c : Curve) (Q : Point c)
    (computeX : ZMod c.n → ZMod c.n → M (Option (ZMod c.p))) (sig m : List UInt8) : M Bool :=
  match decodeSigValue sig with
  | some (r, s) => verifyWith c Q computeX r s (H.hash m)
  | none => pure false

/-- A prime-curve ECDSA verifier for X.509 and TLS signatures. -/
public abbrev Verifier (M : Type → Type) :=
  HashFunction → (c : Curve) → Point c → List UInt8 → List UInt8 → M Bool

/-- Verify a DER-encoded signature using the standard group operation. -/
public def verifyDer (H : HashFunction) (c : Curve) (Q : Point c) (sig m : List UInt8) : Bool :=
  verifyDerWith (M := Id) H c Q (standardX c Q) sig m

end Spec.Ecdsa
