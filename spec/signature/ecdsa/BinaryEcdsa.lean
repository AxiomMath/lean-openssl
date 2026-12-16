module

public import EcBinary
public import Ecdsa

/-!
# ECDSA verification on elliptic curves over binary fields

Sources: [SEC 1 §3.1.2.2.1](https://www.secg.org/sec1-v2.pdf#page=26) step 6 requires
a prime order `n`. Verification uses that assumption to compute the modular inverse.
The spec does not require a separate primality certificate for each named order.

- `verify`: [SEC 1 §4.1.4](https://www.secg.org/sec1-v2.pdf#page=52) steps 1 and 3–8, with the hash
  value `H` as input, and `u₂Q` as
  OpenSSL computes it (`opensslLadderMul`); `e` is spec/signature/ecdsa's
  `bits2int` ([RFC 6979 §2.3.2](https://www.rfc-editor.org/rfc/rfc6979#section-2.3.2)), which equals step 3 as `n` is not a power of two. `s⁻¹ mod n`
  is `s^(n−2) mod n`
  ([SP 800-186 Appendix E.4](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=60)),
  as `n` is prime.
- `verifyDer`: [SEC 1 §4.1.4](https://www.secg.org/sec1-v2.pdf#page=52) with step 2 (`H = Hash(M)`),
  on spec/signature/ecdsa's DER-encoded
  `ECDSA-Sig-Value` of [RFC 3279 §2.2.3](https://www.rfc-editor.org/rfc/rfc3279#section-2.2.3),
  as [RFC 5758 §3.2](https://www.rfc-editor.org/rfc/rfc5758#section-3.2) uses it
-/

namespace Spec.EcBinary

open Spec.Modarith (bits)
open Spec.Ecdsa (bits2int decodeSigValue)

def inRange (c : BinaryCurve) (x : Nat) : Bool := 1 ≤ x && x ≤ c.n - 1

/-- `kQ` as OpenSSL computes `u₂Q`: `k • Q`, but `Q` itself for `Q = (x, 0)` with
`(k + 1)Q = O`, where `kQ` is `−Q = (x, x)`. -/
def opensslLadderMul {c : BinaryCurve} (k : Nat) (Q : Point c) : Point c :=
  -- OpenSSL deviates from SEC 1 §2.2.2 rule 2 (`−(x, y) = (x, x + y)`), a bug: for
  -- `(k + 1)Q = O` its ladder answers `EC_POINT_invert(Q)` (ec2_smpl.c:810-816), which leaves a
  -- point with `y = 0` as it is (ec2_smpl.c:481-492).
  match Q with
  | .some _ y => if y = 0 ∧ (k + 1) • Q = 0 then Q else k • Q
  | .zero => k • Q

/-- Whether `(r, s)` is a signature of the hash value `H` under the public key `Q`. -/
def verify {Hash : HashFunction} (c : BinaryCurve) (Q : Point c) (r s : Nat) (H : Hash.Digest) :
    Bool :=
  -- OpenSSL deviates from SEC 1 §3.2.2.1 step 4: it accepts a key `Q` outside the subgroup of
  -- order `n`, such as `(0, √b)` of order 2.
  if onCurve c Q && inRange c r && inRange c s then
    let e := bits2int (bits c.n) H.toList
    let w := Nat.powMod s (c.n - 2) c.n
    match ((e * w % c.n) • c.G + opensslLadderMul (r * w % c.n) Q).x with
    | none => false
    | some xR => xR.val % c.n = r
  else false

/-- Whether `sig`, in DER, is a signature of the message `m` under the public key `Q`. -/
public def verifyDer (H : HashFunction) (c : BinaryCurve) (Q : Point c) (sig m : List UInt8) :
    Bool :=
  match decodeSigValue sig with
  | some (r, s) => verify c Q r s (H.hash m)
  | none => false

end Spec.EcBinary
