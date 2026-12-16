module

public import Sha3Theorems
import Butterfly

/-!
# ML-KEM: the auxiliary algorithms

Sources: [FIPS 203](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf):
- `q`, `Zq`, `roundedDiv`, `BitRev7`, `subarray`: `⌈x⌋` and `B[k : m]` in
  [§2.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=14)
- `Rq`, `Tq`: [§2.4.4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=17)
- `blocks`, `flattenBlocks`: the `k` encodings or decodings one after the other, as in
  [§5.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=37), Alg. 13, step 19
- `matrixVectorProduct`, `transposeVectorProduct`, `dotProduct`:
  [§2.4.7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=19), Eqs. 2.12–2.14
- `PRF`, `H`, `J`, `G`, `XOF`:
  [§4.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=27), Eqs. 4.2–4.5.
  `XOF` gives all its output in one call, as Eq. 4.6 allows.
- `BitsToBytes`, `BytesToBits`:
  [§4.2.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=29), Algs. 3 and 4
- `ByteEncode`, `ByteDecode`:
  [§4.2.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=29), Algs. 5 and 6
  for `d < 12`
- `ByteEncode₁₂`, `ByteDecode₁₂`:
  [§4.2.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=29), Algs. 5 and 6
  for `d = 12`
- `Compress`, `Decompress`:
  [§4.2.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=29), Eqs. 4.7 and 4.8
- `accepted`, `SampleNTT`:
  [§4.2.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=31), Alg. 7
- `SamplePolyCBD`:
  [§4.2.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=31), Alg. 8
- `ζ`: [§4.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=33)
- `NTTLayer`, `NTT`:
  [§4.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=33), Alg. 9
- `NTTInvLayer`, `NTTInv`:
  [§4.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=33), Alg. 10. A layer
  is one pass of the loop over `len`.
- `BaseCaseMultiply`:
  [§4.3.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=36), Alg. 12
- `MultiplyNTTs`:
  [§4.3.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=36), Alg. 11
-/

namespace Spec.Fips203

open Spec.Sha3 Spec.Notation

/-- `∑ j < w, f j` is `f 0 + f 1 + … + f (w − 1)`. -/
scoped syntax (name := finSum) "∑ " ident " < " term ", " term:67 : term

scoped macro_rules (kind := finSum)
  | `(∑ $j < $w, $body) => `((List.ofFn fun ($j : Fin $w) => $body).sum)

@[expose] public def q : Nat := 3329

public instance : NeZero q := ⟨by decide⟩

/-- `ℤ_q`, the integers modulo `q`. -/
public abbrev Zq : Type := Fin q

/-- An element of `R_q = ℤ_q[X]/(X^256 + 1)`, as its 256 coefficients. -/
public abbrev Rq : Type := Vector Zq 256

/-- An element of `T_q`, as its 256 entries. -/
public abbrev Tq : Type := Vector Zq 256

/-- `⌈a / b⌋`, the integer nearest to `a / b`, with halves rounded up. -/
public def roundedDiv (a b : Nat) : Nat := (2 * a + b) / (2 * b)

public def PRF (η : Nat) (s : Vector UInt8 32) (b : UInt8) : Vector UInt8 (64 * η) :=
  ⟨(SHAKE256 (s.toList ‖ [b]) (8 * (64 * η))).toArray, by
    rw [List.size_toArray]; exact (length_SHA3_SHAKE _ _).2.2.2.2.2⟩

public def H {ℓ : Nat} (s : Vector UInt8 ℓ) : Vector UInt8 32 :=
  ⟨(SHA3_256 s.toList).toArray, by rw [List.size_toArray]; exact (length_SHA3_SHAKE _ 0).2.1⟩

public def J {ℓ : Nat} (s : Vector UInt8 ℓ) : Vector UInt8 32 :=
  ⟨(SHAKE256 s.toList (8 * 32)).toArray, by
    rw [List.size_toArray]; exact (length_SHA3_SHAKE _ _).2.2.2.2.2⟩

/-- `B[start : start + ℓ]`. -/
public def subarray {α : Type} {m : Nat} (B : Vector α m) (start ℓ : Nat) (h : start + ℓ ≤ m) :
    Vector α ℓ :=
  Vector.ofFn fun i => B[start + i.val]'(by omega)

/-- `B` cut into `k` blocks of `m` elements: block `i` is `B[m * i : m * i + m]`. -/
public def blocks {α : Type} {m k : Nat} (B : Vector α (m * k)) : Vector (Vector α m) k :=
  Vector.ofFn fun i => subarray B (m * i.val) m (by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m i.isLt)

/-- `k` blocks of `m` elements, one after the other. -/
public def flattenBlocks {α : Type} {m k : Nat} (v : Vector (Vector α m) k) : Vector α (m * k) :=
  v.flatten.cast (Nat.mul_comm k m)

/-- `(a, b) ← G(c)`, where `G(c) = a ‖ b`. -/
public def G {ℓ : Nat} (c : Vector UInt8 ℓ) : Vector UInt8 32 × Vector UInt8 32 :=
  let ab : Vector UInt8 64 :=
    ⟨(SHA3_512 c.toList).toArray, by rw [List.size_toArray]; exact (length_SHA3_SHAKE _ 0).2.2.2.1⟩
  (subarray ab 0 32 (by decide), subarray ab 32 32 (by decide))

/-- The first `ℓ` bytes that the XOF squeezes after it absorbs `B`. -/
public def XOF (B : Vector UInt8 34) (ℓ : Nat) : List UInt8 := SHAKE128 B.toList (8 * ℓ)

def BitsToBytes {ℓ : Nat} (b : Vector Bool (8 * ℓ)) : Vector UInt8 ℓ :=
  Vector.ofFn fun i => UInt8.ofNat (∑ j < 8, (b[8 * i.val + j.val]'(by omega)).toNat * 2 ^ j.val)

public def BytesToBits {ℓ : Nat} (B : Vector UInt8 ℓ) : Vector Bool (8 * ℓ) :=
  Vector.ofFn fun i => (B[i.val / 8]'(by omega)).toNat.testBit (i.val % 8)

/-- On `F ∈ ℤ_(2^d)^256`: bit `i · d + j` of `b` is bit `j` of `F[i]`. -/
public def ByteEncode (d : Nat) (F : Vector (Fin (2 ^ d)) 256) : Vector UInt8 (32 * d) :=
  BitsToBytes (Vector.ofFn fun k =>
    (F[k.val / d]'(Nat.div_lt_of_lt_mul (by omega))).val.testBit (k.val % d))

public def ByteDecode (d : Nat) (B : Vector UInt8 (32 * d)) : Vector (Fin (2 ^ d)) 256 :=
  let b := BytesToBits B
  Vector.ofFn fun i =>
    ⟨(∑ j < d, (b[i.val * d + j.val]'(by
        have := Nat.mul_le_mul_right d i.isLt; rw [Nat.succ_mul] at this; omega)).toNat * 2 ^ j.val)
      % 2 ^ d, Nat.mod_lt _ (Nat.two_pow_pos d)⟩

public def ByteEncode₁₂ (F : Vector Zq 256) : Vector UInt8 384 :=
  ByteEncode 12 (F.map (Fin.castLE (by decide)))

/-- Each 12-bit value is reduced modulo `q`. -/
public def ByteDecode₁₂ (B : Vector UInt8 384) : Vector Zq 256 :=
  (ByteDecode 12 B).map fun a => Fin.ofNat q a.val

public def Compress (d : Fin 12) (x : Zq) : Fin (2 ^ d.val) :=
  ⟨roundedDiv (2 ^ d.val * x.val) q % 2 ^ d.val, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

public def Decompress (d : Fin 12) (y : Fin (2 ^ d.val)) : Zq :=
  Fin.ofNat q (roundedDiv (q * y.val) (2 ^ d.val))

/-- The values that Alg. 7 accepts from the bytes `C`, in order. -/
public def accepted : List UInt8 → List Zq
  | C₀ :: C₁ :: C₂ :: C =>
    let d₁ := C₀.toNat + 256 * (C₁.toNat % 16)
    let d₂ := C₁.toNat / 16 + 16 * C₂.toNat
    (if h : d₁ < q then [⟨d₁, h⟩] else []) ++ (if h : d₂ < q then [⟨d₂, h⟩] else []) ++ accepted C
  | _ => []

/-- The first 256 values accepted from the first `3 * N` bytes of the XOF's output, or from twice
as many bytes if there are fewer; `none` if the loop does not end. -/
public def SampleNTTFrom (B : Vector UInt8 34) (N : Nat) : Option Tq :=
  let a := accepted (XOF B (3 * N))
  if h : 256 ≤ a.length then some (Vector.ofFn fun j => a[j.val]) else SampleNTTFrom B (2 * N)
partial_fixpoint

/-- The first 256 values accepted from the XOF's output, or `none` if the loop does not end. -/
public def SampleNTT (B : Vector UInt8 34) : Option Tq := SampleNTTFrom B 1

public def SamplePolyCBD (η : Nat) (B : Vector UInt8 (64 * η)) : Rq :=
  let b := BytesToBits B
  Vector.ofFn fun i =>
    let x := ∑ j < η, (b[2 * i.val * η + j.val]'(by
      have := Nat.mul_le_mul_right η i.isLt; rw [Nat.succ_mul] at this
      rw [Nat.mul_assoc]; omega)).toNat
    let y := ∑ j < η, (b[2 * i.val * η + η + j.val]'(by
      have := Nat.mul_le_mul_right η i.isLt; rw [Nat.succ_mul] at this
      rw [Nat.mul_assoc]; omega)).toNat
    Fin.ofNat q x - Fin.ofNat q y

public def ζ : Zq := 17

/-- Bit `j` of `BitRev₇(r)` is bit `6 − j` of `r`. -/
public def BitRev7 (r : Fin 128) : Fin 128 :=
  Fin.ofNat 128 (∑ j < 7, (r.val.testBit (6 - j.val)).toNat * 2 ^ j.val)

/-- Pass `l` of Algorithm 9. Each block uses the next root in bit-reversed order. -/
public def NTTLayer (l : Fin 7) (f : Rq) : Tq :=
  let blocks := 2 ^ l.val
  let len := 2 ^ (7 - l.val)
  butterflyLayer f blocks len (by decide +revert) fun b =>
    let zeta := ζ ^ (BitRev7 (Fin.ofNat 128 (blocks + b))).val
    fun u v => let t := zeta * v; (u + t, u - t)

/-- The passes `len = 128, 64, …, 2`. -/
public def NTT (f : Rq) : Tq :=
  (List.finRange 7).foldl (fun w l => NTTLayer l w) f

/-- Pass `l` of Algorithm 10. The inverse visits the roots in reverse order. -/
public def NTTInvLayer (l : Fin 7) (f : Tq) : Rq :=
  let blocks := 2 ^ (6 - l.val)
  let len := 2 ^ (l.val + 1)
  butterflyLayer f blocks len (by decide +revert) fun b =>
    let zeta := ζ ^ (BitRev7 (Fin.ofNat 128 (2 ^ (7 - l.val) - 1 - b))).val
    fun u v => (u + v, zeta * (v - u))

/-- The passes `len = 2, 4, …, 128`, then every entry times `3303 = 128⁻¹`. -/
public def NTTInv (f : Tq) : Rq :=
  ((List.finRange 7).foldl (fun w l => NTTInvLayer l w) f).map (· * 3303)

/-- `(a₀ + a₁X)(b₀ + b₁X)` modulo `X² − γ`. -/
def BaseCaseMultiply (a₀ a₁ b₀ b₁ γ : Zq) : Zq × Zq :=
  (a₀ * b₀ + a₁ * b₁ * γ, a₀ * b₁ + a₁ * b₀)

/-- Pair `i` of the product is `BaseCaseMultiply` of the pairs `i`, with `γ = ζ^(2BitRev₇(i)+1)`. -/
def MultiplyNTTs (f g : Tq) : Tq :=
  Vector.ofFn fun j =>
    let i := j.val / 2
    let c := BaseCaseMultiply (f[2 * i]'(by omega)) (f[2 * i + 1]'(by omega))
      (g[2 * i]'(by omega)) (g[2 * i + 1]'(by omega))
      (ζ ^ (2 * (BitRev7 ⟨i, by omega⟩).val + 1))
    if j.val % 2 = 0 then c.1 else c.2

/-- `Â ∘ û`. -/
public def matrixVectorProduct {k : Nat} (A : Vector (Vector Tq k) k) (u : Vector Tq k) : Vector Tq k :=
  Vector.ofFn fun i => ∑ j < k, MultiplyNTTs A[i][j] u[j]

/-- `Âᵀ ∘ û`. -/
public def transposeVectorProduct {k : Nat} (A : Vector (Vector Tq k) k) (u : Vector Tq k) :
    Vector Tq k :=
  Vector.ofFn fun i => ∑ j < k, MultiplyNTTs A[j][i] u[j]

/-- `ûᵀ ∘ v̂`. -/
public def dotProduct {k : Nat} (u v : Vector Tq k) : Tq :=
  ∑ j < k, MultiplyNTTs u[j] v[j]

end Spec.Fips203
