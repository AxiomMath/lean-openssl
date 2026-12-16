module

-- Its `@[csimp]` lemmas make compiled code run SHA-3 on lanes (a `@[csimp]` lemma acts only on
-- code compiled after it), and it is `public` because the editor also loads the private imports
-- of the modules that a file imports.
public import Sha3Theorems
import Butterfly
import Endian
import IntegerEncoding

/-!
# ML-DSA signature verification

Sources: [FIPS 204](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf), the verification
of ML-DSA only (no key generation, no signing, no HashML-DSA), with messages of whole bytes.
Its `bitlen` is `bits` of RFC 8017.
- `q`, `Zq`, `Rq`, `Tq`, `modPm`, `infNorm`: `mod±` and `‖·‖∞` in
  [§2.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=15) and
  [§2.4.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=17).
- `ParameterSet`, `ML_DSA_44`, `ML_DSA_65`, `ML_DSA_87`, `ζ`, `d`, `β`:
  [§4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=25), Table 1
- `pkLength`, `sigLength`: the lengths of `pk` and `σ` in
  [Alg. 3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=28)
- `H`, `G`: [§3.7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=23). The
  squeezes of the incremental API read the next bytes of one output, as
  [§3.7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=23) says,
  and a message of bytes needs no `BytesToBits`.
- `BitsToInteger`, `BitsToBytes`:
  [§7.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=38), Algs. 10 and 12.
  `IntegerToBytes(x, 1)` (Alg. 11) is
  the byte `x mod 256`. A bit string is the function `i ↦ y[i]`, and `BytesToBits(z)` (Alg. 13)
  is the bits of the little-endian value of `z`: bit `j` of byte `i` is bit `8i + j`.
  `BitsToBytes` is written for `8ℓ` bits.
- `CoeffFromThreeBytes`:
  [§7.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=38), Alg. 14
- `SimpleBitPack`, `SimpleBitUnpack`, `BitUnpack`, `HintBitUnpack`:
  [§7.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=38), Algs. 16, 18, 19, 21.
  `hintRows` is steps 3–19 of Alg. 21.
- `pkDecode`, `sigDecode`, `w1Encode`:
  [§7.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=43), Algs. 23, 27, 28
- `SampleInBall`: [§7.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=46), Alg. 29
- `acceptedCoefficients`, `RejNTTPoly`:
  [Alg. 30](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=47)
- `ExpandA`:
  [Alg. 32](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=48)
- `Decompose`, `UseHint`:
  [§7.4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=49), Algs. 36 and 40
- `zetas`, `NTTLayer`, `NTT`, `NTTInvLayer`, `NTTInv`, `BitRev8`:
  [§7.5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=52), Algs. 41–43.
  A layer is one pass of the loop over `len`.
- `MultiplyNTT`, `ScalarVectorNTT`, `MatrixVectorNTT`:
  [§7.6](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=55), Algs. 45, 47, 48
  (`AddNTT`, Alg. 44, is `+`)
- `Verify_internal`: [§6.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=35), Alg. 8
- `Verify`: [§5.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=28), Alg. 3

- `verify`: in X.509 (RFC 9881), `Verify` on the octets of `subjectPublicKey`
  ([§4](https://www.rfc-editor.org/rfc/rfc9881#section-4)) and of `signatureValue`
  ([§3](https://www.rfc-editor.org/rfc/rfc9881#section-3)), where `ctx` is empty. A key or a
  signature of another length is not valid
  ([FIPS 204 §3.6.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=22)).
-/

namespace Spec.Fips204

open Spec.Sha3 Spec.Endian Spec.Modarith Fin.IntCast

def q : Nat := 8380417

instance : NeZero q := ⟨by decide⟩

/-- `ℤ_q`, the integers modulo `q`. -/
abbrev Zq : Type := Fin q

/-- An element of `R_q = ℤ_q[X]/(X^256 + 1)`, as its 256 coefficients. -/
abbrev Rq : Type := Vector Zq 256

/-- An element of `T_q`, as its 256 entries. -/
abbrev Tq : Type := Vector Zq 256

/-- `m mod± α`, in `(−⌈α/2⌉, ⌊α/2⌋]`. -/
def modPm (m : Int) (α : Nat) : Int :=
  let r := m % α
  if r > α / 2 then r - α else r

/-- `‖z‖∞` for `z ∈ R^ℓ`: the largest absolute value of a coefficient. -/
def infNorm {ℓ : Nat} (z : Vector (Vector Int 256) ℓ) : Nat :=
  z.foldl (fun m w => w.foldl (fun m x => max m x.natAbs) m) 0

/-- The rows of Table 1 that verification uses; `lambda` is `λ`. -/
public structure ParameterSet where
  τ : Nat
  lambda : Nat
  γ₁ : Nat
  γ₂ : Nat
  k : Nat
  ℓ : Nat
  η : Nat
  ω : Nat
  deriving @[expose] DecidableEq

public def ML_DSA_44 : ParameterSet := ⟨39, 128, 2 ^ 17, (q - 1) / 88, 4, 4, 2, 80⟩

public def ML_DSA_65 : ParameterSet := ⟨49, 192, 2 ^ 19, (q - 1) / 32, 6, 5, 4, 55⟩

public def ML_DSA_87 : ParameterSet := ⟨60, 256, 2 ^ 19, (q - 1) / 32, 8, 7, 2, 75⟩

def ζ : Nat := 1753

def d : Nat := 13

def ParameterSet.β (P : ParameterSet) : Nat := P.τ * P.η

/-- `32 + 32k(bitlen(q − 1) − d)`. -/
public def pkLength (P : ParameterSet) : Nat := 32 + 32 * P.k * (bits (q - 1) - d)

/-- `λ/4 + ℓ · 32 · (1 + bitlen(γ₁ − 1)) + ω + k`. -/
public def sigLength (P : ParameterSet) : Nat :=
  P.lambda / 4 + P.ℓ * 32 * (1 + bits (P.γ₁ - 1)) + P.ω + P.k

def H (str : List UInt8) (ℓ : Nat) : List UInt8 := SHAKE256 str (8 * ℓ)

def G (str : List UInt8) (ℓ : Nat) : List UInt8 := SHAKE128 str (8 * ℓ)

/-- On the bits `y 0, …, y (α − 1)`. -/
def BitsToInteger (α : Nat) (y : Nat → Bool) : Nat :=
  (List.range α).foldr (fun i x => 2 * x + (y i).toNat) 0

/-- On the bits `y 0, …, y (8ℓ − 1)`. -/
def BitsToBytes (ℓ : Nat) (y : Nat → Bool) : List UInt8 :=
  (List.range ℓ).map fun i =>
    UInt8.ofNat ((List.range 8).map fun j => (y (8 * i + j)).toNat * 2 ^ j).sum

def CoeffFromThreeBytes (b₀ b₁ b₂ : UInt8) : Option Zq :=
  let b₂' := if b₂.toNat > 127 then b₂.toNat - 128 else b₂.toNat
  let z := 2 ^ 16 * b₂' + 2 ^ 8 * b₁.toNat + b₀.toNat
  if h : z < q then some ⟨z, h⟩ else none

/-- Bit `j` of `IntegerToBits(wᵢ, c)` is bit `j` of `wᵢ`. -/
def SimpleBitPack (w : Vector Nat 256) (b : Nat) : List UInt8 :=
  let c := bits b
  BitsToBytes (32 * c) fun i => w[i / c]!.testBit (i % c)

/-- `z` is the little-endian value of `v`, whose bits are `BytesToBits(v)`. -/
def SimpleBitUnpack (v : List UInt8) (b : Nat) : Vector Nat 256 :=
  let c := bits b
  let z := leValue v
  Vector.ofFn fun i => BitsToInteger c fun j => z.testBit (i.val * c + j)

/-- `z` is the little-endian value of `v`, whose bits are `BytesToBits(v)`. -/
def BitUnpack (v : List UInt8) (a b : Nat) : Vector Int 256 :=
  let c := bits (a + b)
  let z := leValue v
  Vector.ofFn fun i => (b : Int) - BitsToInteger c fun j => z.testBit (i.val * c + j)

/-- Rows `i, …, k − 1` from `Index`, as the positions of their 1s, or `none` (`⊥`).
`positions` is `y[Index], …, y[y[ω + i] − 1]`, which step 9 asks to increase. -/
def hintRows (k ω : Nat) (y : List UInt8) (i Index : Nat) : Option (List (List Nat)) :=
  if i < k then
    let last := (y.getD (ω + i) 0).toNat
    if last < Index ∨ last > ω then none
    else
      let positions := ((y.drop Index).take (last - Index)).map UInt8.toNat
      if (positions.zip positions.tail).all fun (a, b) => a < b then
        (hintRows k ω y (i + 1) last).map (positions :: ·)
      else none
  else if ((y.take ω).drop Index).all (· = 0) then some [] else none
termination_by k - i

def HintBitUnpack (k ω : Nat) (y : List UInt8) : Option (Vector (Vector Bool 256) k) :=
  (hintRows k ω y 0 0).map fun rows =>
    Vector.ofFn fun i => Vector.ofFn fun j => (rows.getD i.val []).contains j.val

/-- `(ρ, t₁)`. -/
def pkDecode (P : ParameterSet) (pk : List UInt8) : List UInt8 × Vector (Vector Nat 256) P.k :=
  let c := bits (q - 1) - d
  (pk.take 32, Vector.ofFn fun i =>
    SimpleBitUnpack ((pk.drop (32 + 32 * c * i.val)).take (32 * c)) (2 ^ c - 1))

/-- `(c̃, z, h)`, with `h = none` for `⊥`. -/
def sigDecode (P : ParameterSet) (σ : List UInt8) :
    List UInt8 × Vector (Vector Int 256) P.ℓ × Option (Vector (Vector Bool 256) P.k) :=
  let c := 1 + bits (P.γ₁ - 1)
  let x (i : Nat) := (σ.drop (P.lambda / 4 + 32 * c * i)).take (32 * c)
  (σ.take (P.lambda / 4), Vector.ofFn (fun i => BitUnpack (x i.val) (P.γ₁ - 1) P.γ₁),
    HintBitUnpack P.k P.ω (σ.drop (P.lambda / 4 + 32 * c * P.ℓ)))

def w1Encode (P : ParameterSet) (w₁ : Vector (Vector Nat 256) P.k) : List UInt8 :=
  w₁.toList.flatMap fun w => SimpleBitPack w ((q - 1) / (2 * P.γ₂) - 1)

/-- Alg. 29 on the first `N` bytes of `H(ρ)`, which steps 4, 7 and 9 squeeze in order, or on
`2N` bytes if the loop needs more; `none` if the loop does not end. Bit `i` of `h` is bit `i`
of `BytesToBits(s)`. -/
def SampleInBallFrom (τ : Nat) (ρ : List UInt8) (N : Nat) : Option (Vector Int 256) :=
  let s := H ρ N
  let h := leValue (s.take 8)
  let step (cs : Vector Int 256 × List UInt8) (i : Nat) : Option (Vector Int 256 × List UInt8) :=
    match cs.2.dropWhile (·.toNat > i) with
    | j :: rest =>
      let c := cs.1
      some ((c.set! i c[j.toNat]!).set! j.toNat ((-1) ^ (h.testBit (i + τ - 256)).toNat), rest)
    | [] => none
  match (List.range' (256 - τ) τ).foldlM step (Vector.replicate 256 0, s.drop 8) with
  | some (c, _) => some c
  | none => SampleInBallFrom τ ρ (2 * N)
partial_fixpoint

/-- Starting with one output block of SHAKE256, 136 bytes. -/
def SampleInBall (τ : Nat) (ρ : List UInt8) : Option (Vector Int 256) := SampleInBallFrom τ ρ 136

/-- The values that steps 4–10 of Alg. 30 accept from the bytes `s`, in order. -/
def acceptedCoefficients : List UInt8 → List Zq
  | b₀ :: b₁ :: b₂ :: s => (CoeffFromThreeBytes b₀ b₁ b₂).toList ++ acceptedCoefficients s
  | _ => []

/-- The first 256 values accepted from the first `3N` bytes of `G(ρ)`, or from twice as many
bytes if there are fewer; `none` if the loop does not end. -/
def RejNTTPolyFrom (ρ : List UInt8) (N : Nat) : Option Tq :=
  let a := acceptedCoefficients (G ρ (3 * N))
  if h : 256 ≤ a.length then some (Vector.ofFn fun j => a[j.val]) else RejNTTPolyFrom ρ (2 * N)
partial_fixpoint

/-- Starting with five output blocks of SHAKE128, 840 bytes. -/
def RejNTTPoly (ρ : List UInt8) : Option Tq := RejNTTPolyFrom ρ 280

/-- `Â`, or `none` if one of the calls is `none`. -/
def ExpandA (P : ParameterSet) (ρ : List UInt8) : Option (Vector (Vector Tq P.ℓ) P.k) :=
  Vector.ofFnM fun r => Vector.ofFnM fun s =>
    RejNTTPoly (ρ ++ [UInt8.ofNat s.val, UInt8.ofNat r.val])

/-- `(r₁, r₀)`. -/
def Decompose (γ₂ : Nat) (r : Zq) : Int × Int :=
  let rPlus : Int := r.val
  let r₀ := modPm rPlus (2 * γ₂)
  if rPlus - r₀ = q - 1 then (0, r₀ - 1) else ((rPlus - r₀) / (2 * γ₂ : Nat), r₀)

def UseHint (γ₂ : Nat) (h : Bool) (r : Zq) : Int :=
  let m : Int := ((q - 1) / (2 * γ₂) : Nat)
  let (r₁, r₀) := Decompose γ₂ r
  if h ∧ r₀ > 0 then (r₁ + 1) % m
  else if h ∧ r₀ ≤ 0 then (r₁ - 1) % m
  else r₁

/-- `b_rev[i] = b[7 − i]`, where `b[i]` is bit `i` of `m`. -/
def BitRev8 (m : Fin 256) : Fin 256 :=
  Fin.ofNat 256 (BitsToInteger 8 fun i => m.val.testBit (7 - i))

/-- `zetas[m] = ζ^BitRev₈(m) mod q`. -/
def zetas : Vector Zq 256 := Vector.ofFn fun m => Fin.ofNat q (ζ ^ (BitRev8 m).val)

/-- Pass `l` of Algorithm 41. -/
def NTTLayer (l : Fin 8) (w : Rq) : Tq :=
  let blocks := 2 ^ l.val
  let len := 2 ^ (7 - l.val)
  butterflyLayer w blocks len (by decide +revert) fun b =>
    let z := zetas[Fin.ofNat 256 (blocks + b)]
    fun u v => let t := z * v; (u + t, u - t)

/-- The passes `len = 128, 64, …, 1`. -/
def NTT (w : Rq) : Tq := (List.finRange 8).foldl (fun w l => NTTLayer l w) w

/-- Pass `l` of Algorithm 42. -/
def NTTInvLayer (l : Fin 8) (w : Tq) : Rq :=
  let blocks := 2 ^ (7 - l.val)
  let len := 2 ^ l.val
  butterflyLayer w blocks len (by decide +revert) fun b =>
    let z := -zetas[Fin.ofNat 256 (2 ^ (8 - l.val) - 1 - b)]
    fun u v => (u + v, z * (u - v))

/-- The passes `len = 1, 2, …, 128`, then every entry times `f = 8347681 = 256⁻¹`. -/
def NTTInv (ŵ : Tq) : Rq :=
  ((List.finRange 8).foldl (fun w l => NTTInvLayer l w) ŵ).map (8347681 * ·)

def MultiplyNTT (a b : Tq) : Tq := Vector.ofFn fun i => a[i] * b[i]

def ScalarVectorNTT {ℓ : Nat} (c : Tq) (v : Vector Tq ℓ) : Vector Tq ℓ := v.map (MultiplyNTT c)

def MatrixVectorNTT {k ℓ : Nat} (M : Vector (Vector Tq ℓ) k) (v : Vector Tq ℓ) : Vector Tq k :=
  Vector.ofFn fun i => (List.ofFn fun j : Fin ℓ => MultiplyNTT M[i][j] v[j]).foldl (· + ·)
    (Vector.replicate 256 0)

/-- With `M′` as bytes. `none` (`⊥` of `h`, or a loop that does not end) is `false`. -/
def Verify_internal (P : ParameterSet) (pk M' σ : List UInt8) : Bool :=
  let (ρ, t₁) := pkDecode P pk
  let (cTilde, z, h) := sigDecode P σ
  (do
    let h ← h
    let AHat ← ExpandA P ρ
    let tr := H pk 64
    let μ := H (tr ++ M') 64
    let c ← SampleInBall P.τ cTilde
    let zHat := z.map fun (zᵢ : Vector Int 256) => NTT (zᵢ.map Int.cast)
    let tHat := t₁.map fun (tᵢ : Vector Nat 256) => NTT (tᵢ.map fun t => Fin.ofNat q (t * 2 ^ d))
    let cHat := NTT (c.map Int.cast)
    let w'Approx := (MatrixVectorNTT AHat zHat - ScalarVectorNTT cHat tHat).map NTTInv
    let w'₁ : Vector (Vector Nat 256) P.k :=
      Vector.ofFn fun i => Vector.ofFn fun j => (UseHint P.γ₂ h[i][j] w'Approx[i][j]).toNat
    let cTilde' := H (μ ++ w1Encode P w'₁) (P.lambda / 4)
    return (infNorm z < P.γ₁ - P.β && cTilde == cTilde' : Bool)).getD false

/-- `none` (`⊥`) if `ctx` is longer than 255 bytes. -/
def Verify (P : ParameterSet) (pk M σ ctx : List UInt8) : Option Bool :=
  if ctx.length > 255 then none
  else some (Verify_internal P pk ([0, UInt8.ofNat ctx.length] ++ ctx ++ M) σ)

public def verify (P : ParameterSet) (pk message ctx signature : List UInt8) : Bool :=
  pk.length = pkLength P && signature.length = sigLength P
    && Verify P pk message signature ctx == some true

end Spec.Fips204
