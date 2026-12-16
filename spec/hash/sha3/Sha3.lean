module

public import Notation
public import Block
public import CeilDiv
public import Padding
public import HashFunction
import CeilDivTheorems
import all Padding

/-!
# SHA-3 and SHAKE

Sources: [FIPS 202](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf), written for the
width b = 1600 only (w = 64, ℓ = 6), the width that SHA-3 uses:
- `State`: `A[x, y]` and `A[x, y, z]` in [§3.1.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=16)
- `stateOfString`: [§3.1.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=17)
- `stringOfState`: [§3.1.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=18)
- `θ`: [§3.2.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=19), Alg. 1
- `ρ`: [§3.2.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=20), Alg. 2, Table 2
- `π`: [§3.2.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=22), Alg. 3
- `χ`: [§3.2.4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=23), Alg. 4
- `rc`: [§3.2.5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=23), Alg. 5
- `RC`, `ι`: [§3.2.5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=23), Alg. 6
- `Rnd`, `keccakP`: [§3.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=24), Alg. 7
- `ValidRate`, `absorbBlock`, `squeeze`, `SPONGE`: [§4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=25), Alg. 8
- `pad10star1`, `pad10star1_mod`: [§5.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=27), Alg. 9
- `KECCAK`: [§5.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=28)
- `SHA3_224`, `SHA3_256`, `SHA3_384`, `SHA3_512`: [§6.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=28)
- `SHAKE128`, `SHAKE256`: [§6.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=28). Written
  for messages of whole bytes only, read with `h2b` and output with `b2h`.
- `length_SHA3_SHAKE`, `Variant`, `digestLen`, `hash`, `hashFunction`: [§6.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=28)
  (output length `d`) and [§6.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=28)
- `blockLen`: the rate `r = 1600 − c` of [§6.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=28), the length of the blocks `Pᵢ` of
  [§4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=25), Alg. 8, step 3, as the block size `B` of
  [FIPS 198-1 §2.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.198-1.pdf#page=9)
- `h2b`, `b2h`: [Appendix B.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=34), Algs. 10 and 11, on the bytes
  `hᵢ = 16 ⋅ H₂ᵢ + H₂ᵢ₊₁`
-/

namespace Spec.Sha3

open Spec.Block (chunks)
open Spec.Notation

/-- Table 1: `ℓ = log₂(b / 25) = 6` for `b = 1600`. -/
def ℓ : Nat := 6

/-- A state array as its 25 lanes: lane `(x, y)` at index `x + 5 * y`, with bit `z` of value
`2 ^ z`. -/
public abbrev State := Vector UInt64 25

def State.lane (A : State) (x y : Fin 5) : UInt64 := A[x.val + 5 * y.val]

public def State.bit (A : State) (x y : Fin 5) (z : Fin 64) : Bool := (A.lane x y).toBitVec[z.val]

/-- `A[x, y]`: the lane `(x, y)`. -/
scoped syntax:max (name := laneIndex) term noWs "[" term ", " term "]" : term

/-- `A[x, y, z]`: the bit `(x, y, z)`. -/
scoped syntax:max (name := bitIndex) term noWs "[" term ", " term ", " term "]" : term

scoped macro_rules (kind := laneIndex)
  | `($A[$x, $y]) => `(State.lane $A $x $y)

scoped macro_rules (kind := bitIndex)
  | `($A[$x, $y, $z]) => `(State.bit $A $x $y $z)

/-- The state array with the lanes `f x y`. -/
def ofLanes (f : Fin 5 → Fin 5 → UInt64) : State :=
  #v[f 0 0, f 1 0, f 2 0, f 3 0, f 4 0,
     f 0 1, f 1 1, f 2 1, f 3 1, f 4 1,
     f 0 2, f 1 2, f 2 2, f 3 2, f 4 2,
     f 0 3, f 1 3, f 2 3, f 3 3, f 4 3,
     f 0 4, f 1 4, f 2 4, f 3 4, f 4 4]

/-- `BitVec.ofBoolListLE` makes the first bit of a lane its bit of value `2 ^ 0`. -/
public def stateOfString (S : List Bool) : State :=
  ofLanes fun x y =>
    UInt64.ofNat (BitVec.ofBoolListLE ((S.drop (64 * (5 * y.val + x.val))).take 64)).toNat

public def stringOfState (A : State) : List Bool :=
  let Lane (i j : Fin 5) := (List.finRange 64).map fun z => A[i, j, z]
  let Plane (j : Fin 5) := Lane 0 j ‖ Lane 1 j ‖ Lane 2 j ‖ Lane 3 j ‖ Lane 4 j
  Plane 0 ‖ Plane 1 ‖ Plane 2 ‖ Plane 3 ‖ Plane 4

/-- `Fin 5` computes mod 5, and bit `z` of `ROTL^1 a` is bit `(z − 1) mod w` of `a`. -/
public def θ (A : State) : State :=
  let C (x : Fin 5) := A[x, 0] ⊕ A[x, 1] ⊕ A[x, 2] ⊕ A[x, 3] ⊕ A[x, 4]
  let D (x : Fin 5) := C (x - 1) ⊕ ROTL^1 (C (x + 1))
  ofLanes fun x y => A[x, y] ⊕ D x

/-- Table 2, with the rows and columns in the order 0, …, 4 (Table 2 prints `y = 2, 1, 0, 4, 3`
and `x = 3, 4, 0, 1, 2`). -/
public def offset (x y : Fin 5) : Nat :=
  (#v[#v[  0,   1, 190,  28,  91],
      #v[ 36, 300,   6,  55, 276],
      #v[  3,  10, 171, 153, 231],
      #v[105,  45,  15,  21, 136],
      #v[210,  66, 253, 120,  78]] : Vector (Vector Nat 5) 5)[y][x]

/-- Step 3a with the offsets of Table 2: bit `z` of `ROTL^n a` is bit `(z − n) mod w` of
`a`. -/
public def ρ (A : State) : State := ofLanes fun x y => ROTL^(Fin.ofNat 64 (offset x y)) A[x, y]

public def π (A : State) : State := ofLanes fun x y => A[x + 3 * y, x]

/-- `⊕ 1` is `~~~` and `·` is `&&&`. -/
public def χ (A : State) : State := ofLanes fun x y => A[x, y] ⊕ (~~~A[x + 1, y] &&& A[x + 2, y])

/-- One pass of step 3 on the register `R`. -/
def rcStep (R : Vector Bool 8) : Vector Bool 8 :=
  let R : Vector Bool 9 := #v[false] ‖ R
  let R := R.set 0 (R[0] ^^ R[8])
  let R := R.set 4 (R[4] ^^ R[8])
  let R := R.set 5 (R[5] ^^ R[8])
  let R := R.set 6 (R[6] ^^ R[8])
  (R.take 8).cast (by decide)

def rc (t : Int) : Bool :=
  if t % 255 = 0 then true
  else
    (Nat.repeat rcStep (t % 255).toNat #v[true, false, false, false, false, false, false, false])[0]

/-- Steps 2–3 of Alg. 6. -/
public def RC (ir : Int) : UInt64 :=
  (List.range (ℓ + 1)).foldl (fun RC (j : Nat) =>
    if rc (j + 7 * ir) then RC ||| ((1 : UInt64) <<< (2 ^ j - 1).toUInt64) else RC) 0

public def ι (A : State) (ir : Int) : State :=
  ofLanes fun x y => if x = 0 ∧ y = 0 then A[x, y] ⊕ RC ir else A[x, y]

public def Rnd (A : State) (ir : Int) : State := ι (χ (π (ρ (θ A)))) ir

public def keccakP (nr : Nat) (S : List Bool) : List Bool :=
  stringOfState ((List.range nr).foldl (fun A (i : Nat) => Rnd A (12 + 2 * ℓ - nr + i : Int))
    (stateOfString S))

scoped notation "KECCAK-p[1600, " nr "]" => keccakP nr

public abbrev ValidRate (r : Nat) : Prop := 0 < r ∧ r < 1600

/-- `%` on `Int` is the remainder in `0, …, x − 1`, as FIPS 202's mod. -/
public def pad10star1 (x m : Nat) : List Bool :=
  let j := (-(m : Int) - 2) % x
  [true] ‖ List.replicate j.toNat false ‖ [true]

/-- `m + len(pad10star1 x m)` is a multiple of `x`. -/
public theorem pad10star1_mod {x : Nat} (hx : 0 < x) (m : Nat) :
    (m + (pad10star1 x m).length) % x = 0 := by
  have hnn := Int.emod_nonneg (-(m : Int) - 2) (by omega : (x : Int) ≠ 0)
  have hdvd : (x : Int) ∣ (m : Int) + 2 + (-(m : Int) - 2) % x := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.add_emod_emod, show (m : Int) + 2 + (-(m : Int) - 2) = 0 by omega, Int.zero_emod]
  have e : ((m + (pad10star1 x m).length : Nat) : Int)
      = (m : Int) + 2 + (-(m : Int) - 2) % x := by
    simp only [pad10star1, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    omega
  exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp (e ▸ hdvd))

/-- Step 6 for one block. -/
public def absorbBlock (f : List Bool → List Bool) (r : Nat) (S Pi : List Bool) : List Bool :=
  f (S.zipWith (· ^^ ·) (Pi ‖ List.replicate (1600 - r) false))

/-- Steps 8 and 10, `n` times. -/
public def squeeze (f : List Bool → List Bool) (r : Nat) : Nat → List Bool → List Bool
  | 0, _ => []
  | n + 1, S => S.take r ‖ squeeze f r n (f S)

/-- Steps 8–10 run step 8 `⌈d / r⌉` times; for `d = 0` that is zero times, with the same empty
output. -/
public def SPONGE (f : List Bool → List Bool) (pad : Nat → Nat → List Bool) (r : Nat)
    (hpad : ∀ m, (m + (pad r m).length) % r = 0) (N : List Bool) (d : Nat) (_hr : ValidRate r) :
    List Bool :=
  let P := N ‖ pad r N.length
  let S := (chunks r P (List.length_append ▸ hpad N.length)).foldl (absorbBlock f r)
    (List.replicate 1600 false)
  (squeeze f r ⌈d / r⌉ S).take d

public def KECCAK (c : Nat) (N : List Bool) (d : Nat) (hc : ValidRate (1600 - c) := by decide) :
    List Bool :=
  SPONGE KECCAK-p[1600, 24] pad10star1 (1600 - c) (pad10star1_mod hc.1) N d hc

scoped notation "KECCAK[" c "]" => KECCAK c

public def h2b (H : List UInt8) : List Bool :=
  H.flatMap fun h => (List.range 8).map fun j => h.toNat.testBit j

public def b2h (S : List Bool) : List UInt8 :=
  let T := S ‖ Spec.zeroPad 8 false S
  (List.range (T.length / 8)).map fun i =>
    UInt8.ofNat ((List.range 8).map fun j => (T.getD (8 * i + j) false).toNat * 2 ^ j).sum

public def SHA3_224 (M : List UInt8) : List UInt8 := b2h (KECCAK[448] (h2b M ‖ [false, true]) 224)

public def SHA3_256 (M : List UInt8) : List UInt8 := b2h (KECCAK[512] (h2b M ‖ [false, true]) 256)

public def SHA3_384 (M : List UInt8) : List UInt8 := b2h (KECCAK[768] (h2b M ‖ [false, true]) 384)

public def SHA3_512 (M : List UInt8) : List UInt8 := b2h (KECCAK[1024] (h2b M ‖ [false, true]) 512)

public def SHAKE128 (M : List UInt8) (d : Nat) : List UInt8 :=
  b2h (KECCAK[256] (h2b M ‖ [true, true, true, true]) d)

public def SHAKE256 (M : List UInt8) (d : Nat) : List UInt8 :=
  b2h (KECCAK[512] (h2b M ‖ [true, true, true, true]) d)

/-- The digests have `d / 8` bytes, and SHAKE with `d = 8 n` has `n` bytes. -/
public theorem length_SHA3_SHAKE (M : List UInt8) (n : Nat) :
    (SHA3_224 M).length = 28 ∧ (SHA3_256 M).length = 32 ∧ (SHA3_384 M).length = 48
    ∧ (SHA3_512 M).length = 64 ∧ (SHAKE128 M (8 * n)).length = n
    ∧ (SHAKE256 M (8 * n)).length = n := by
  have hf : ∀ S, (KECCAK-p[1600, 24] S).length = 1600 := by simp [keccakP, stringOfState]
  have hK : ∀ (c : Nat) (hc : ValidRate (1600 - c)) (N : List Bool) (d : Nat),
      (b2h (KECCAK c N (8 * d) hc)).length = d := by
    intro c hc N d
    have hS : ∀ (L : List (List Bool)) (S : List Bool), S.length = 1600 →
        (L.foldl (absorbBlock KECCAK-p[1600, 24] (1600 - c)) S).length = 1600 := by
      intro L
      induction L with
      | nil => intro S hS; exact hS
      | cons P L ih => intro S _; exact ih _ (hf _)
    have hlen : ∀ (k : Nat) (S : List Bool), S.length = 1600 →
        (squeeze KECCAK-p[1600, 24] (1600 - c) k S).length = k * (1600 - c) := by
      intro k
      induction k with
      | zero => intro S _; simp [squeeze]
      | succ k ih =>
        intro S hS
        rw [squeeze, List.length_append, ih _ (hf S), List.length_take, hS,
          Nat.min_eq_left (by omega), Nat.succ_mul, Nat.add_comm]
    have hd := Spec.le_ceilDiv_mul (8 * d) (1600 - c) hc.1
    have hlK : (KECCAK c N (8 * d) hc).length = 8 * d := by
      simp only [KECCAK, SPONGE, List.length_take]
      rw [hlen _ _ (hS _ _ (List.length_replicate ..))]
      exact Nat.min_eq_left hd
    simp [b2h, Spec.zeroPad, hlK]
  exact ⟨hK 448 (by decide) _ 28, hK 512 (by decide) _ 32, hK 768 (by decide) _ 48,
    hK 1024 (by decide) _ 64, hK 256 (by decide) _ n, hK 512 (by decide) _ n⟩

/-- The four SHA-3 hash functions. -/
public inductive Variant where
  | sha3_224 | sha3_256 | sha3_384 | sha3_512
  deriving @[expose] DecidableEq, Repr

/-- The rate `r = 1600 − c`, in bytes. -/
public abbrev blockLen : Variant → Nat
  | .sha3_224 => 144 | .sha3_256 => 136 | .sha3_384 => 104 | .sha3_512 => 72

/-- The digest length `d`, in bytes. -/
public abbrev digestLen : Variant → Nat
  | .sha3_224 => 28 | .sha3_256 => 32 | .sha3_384 => 48 | .sha3_512 => 64

public def hash : (v : Variant) → List UInt8 → Vector UInt8 (digestLen v)
  | .sha3_224, M => ⟨(SHA3_224 M).toArray, by simp [(length_SHA3_SHAKE M 0).1]⟩
  | .sha3_256, M => ⟨(SHA3_256 M).toArray, by simp [(length_SHA3_SHAKE M 0).2.1]⟩
  | .sha3_384, M => ⟨(SHA3_384 M).toArray, by simp [(length_SHA3_SHAKE M 0).2.2.1]⟩
  | .sha3_512, M => ⟨(SHA3_512 M).toArray, by simp [(length_SHA3_SHAKE M 0).2.2.2.1]⟩

public abbrev hashFunction (v : Variant) : Spec.HashFunction where
  B := blockLen v
  L := digestLen v
  hash := Sha3.hash v
  L_pos := by cases v <;> decide
  L_le_B := by cases v <;> decide

end Spec.Sha3
