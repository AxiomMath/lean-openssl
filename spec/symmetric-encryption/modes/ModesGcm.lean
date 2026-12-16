module

public import Modes
public import PaddingTheorems
import all Padding
import all Modes

/-!
# GCM

Sources: [NIST SP 800-38D](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf):
- `ivLenOk`: [§5.2.1.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=16)
- `tagBytesOk`: [§5.2.1.2](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=16)
- `inc32`: [§6.2](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=19)
- `shiftRight1`: [§6.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=18) (`X >> 1`)
- `rBlock`, `blockMul`: [§6.3](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=19), Algorithm 1
- `ghash`: [§6.4](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=20), Algorithm 2
- `gctr`: [§6.5](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=21), Algorithm 3
- `j0`, `tagOf`, `gcmAe`: [§7.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=22), Algorithm 4
- `gcmAd`: [§7.2](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=24), Algorithm 5

Lengths are in bytes. §5.2.1.1's limits, `len(P) ≤ 2³⁹ − 256` and `len(A) ≤ 2⁶⁴ − 1` bits, are
not checked here, but OpenSSL refuses longer inputs: more than 2³⁶ − 32 bytes of `P` or `C`, or
more than 2⁶¹ bytes of `A`. Past the limit on `P`, `inc₃₂` wraps after 2³² blocks, so a block of
`P` is encrypted under `CIPHₖ(J₀)`, the block that masks the tag. Past 2⁶⁴ bits, `[len(A)]₆₄` and
`[len(C)]₆₄` wrap.
-/

namespace Spec.Modes

open Spec.Notation
open Spec.Block (vectorChunks)
open Spec.Endian (beFixedBytes)

/-- §5.2.1.1: the IV length `n`, in bytes. -/
public def ivLenOk (n : Nat) : Bool :=
  -- Unspecified in NIST SP 800-38D §5.2.1.1, which permits smaller maxima; OpenSSL's choice:
  -- 128 bytes.
  1 ≤ n && n ≤ 128

/-- §5.2.1.2: the tag length `t`, in bytes. -/
public def tagBytesOk (t : Nat) : Bool :=
  -- OpenSSL deviates from NIST SP 800-38D §5.2.1.2: it accepts every byte length from 1 to 16.
  -- The standard fixes one length per key: 12–16 bytes, or 4 or 8 under Appendix C.
  1 ≤ t && t ≤ 16

/-- §6.2: `inc₃₂(X)`, the last 32 bits plus one, modulo 2³². -/
def inc32 (X : Block) : Block :=
  ⟨(incBytes 4 X.toList).toArray, by
    simp [incBytes, Spec.Endian.length_beFixedBytes]; decide⟩

/-- §6.1: `X >> 1`. -/
def shiftRight1 (X : Block) : Block :=
  ⟨(List.zipWith (fun (prev b : UInt8) => (b >>> 1) ||| ((prev &&& 1) <<< 7)) (0 :: X.toList)
    X.toList).toArray, by simp⟩

/-- §6.3: `R = 11100001 ‖ 0¹²⁰`. -/
def rBlock : Block := ⟨(0xe1 :: List.replicate 15 0).toArray, rfl⟩

/-- §6.3, Algorithm 1: `X • Y`, with the bits `x₀ x₁ … x₁₂₇` of `X` taken from the left. -/
def blockMul (X Y : Block) : Block :=
  let x := X.toList.flatMap fun b => (List.range 8).map fun i => (b >>> UInt8.ofNat (7 - i)) &&& 1
  (x.foldl (fun (Z, V) xi =>
      (if xi = 1 then Z ⊕ V else Z,
        if V[15] &&& 1 = 1 then shiftRight1 V ⊕ rBlock else shiftRight1 V))
    (Vector.replicate blockBytes 0, Y)).1

/-- §6.4, Algorithm 2: `Y₀ = 0¹²⁸` and `Yᵢ = (Yᵢ₋₁ ⊕ Xᵢ) • H`. -/
def ghash (H : Block) (X : List UInt8) (hX : X.length % blockBytes = 0) : Block :=
  (vectorChunks blockBytes X hX).foldl (fun Y Xi => blockMul (Y ⊕ Xi) H)
    (Vector.replicate blockBytes 0)

/-- §6.5, Algorithm 3: `CB₁ = ICB`, `CBᵢ = inc₃₂(CBᵢ₋₁)`, and `Yᵢ = Xᵢ ⊕ CIPHₖ(CBᵢ)`. -/
public def gctr (ciph : Block → Block) (ICB : Block) (X : List UInt8) : List UInt8 :=
  xorOutputBlocks (fun i => ciph (Nat.repeat inc32 i ICB)) X

/-- §7.1 step 2: `J₀ = IV ‖ 0³¹ ‖ 1` if `len(IV) = 96`, else
`J₀ = GHASH_H(IV ‖ 0ˢ⁺⁶⁴ ‖ [len(IV)]₆₄)`. -/
def j0 (H : Block) (IV : List UInt8) : Block :=
  if h : IV.length = 12 then ⟨(IV ++ [0, 0, 0, 1]).toArray, by simp [h, blockBytes]⟩
  else
    ghash H (IV ++ Spec.zeroPad blockBytes 0 IV ++ List.replicate 8 0
      ++ beFixedBytes 8 (Fin.ofNat _ (8 * IV.length))) (by
        have := Spec.length_append_zeroPad_mod (k := blockBytes) (by decide) 0 IV
        simp only [List.length_append, List.length_replicate, Spec.Endian.length_beFixedBytes,
          blockBytes] at this ⊢
        omega)

/-- §7.1 steps 4–6: `S = GHASH_H(A ‖ 0ᵛ ‖ C ‖ 0ᵘ ‖ [len(A)]₆₄ ‖ [len(C)]₆₄)` and
`T = MSB_t(GCTRₖ(J₀, S))`. -/
def tagOf (ciph : Block → Block) (H J₀ : Block) (A C : List UInt8) (t : Nat) : List UInt8 :=
  let S := ghash H (A ++ Spec.zeroPad blockBytes 0 A ++ C ++ Spec.zeroPad blockBytes 0 C
    ++ beFixedBytes 8 (Fin.ofNat _ (8 * A.length)) ++ beFixedBytes 8 (Fin.ofNat _ (8 * C.length)))
    (by
      have hA := Spec.length_append_zeroPad_mod (k := blockBytes) (by decide) 0 A
      have hC := Spec.length_append_zeroPad_mod (k := blockBytes) (by decide) 0 C
      simp only [List.length_append, Spec.Endian.length_beFixedBytes, blockBytes] at hA hC ⊢
      omega)
  (gctr ciph J₀ S.toList).take t

/-- §7.1, Algorithm 4: `GCM-AEₖ(IV, P, A) = (C, T)`, with `H = CIPHₖ(0¹²⁸)` and
`C = GCTRₖ(inc₃₂(J₀), P)`. -/
public def gcmAe (ciph : Block → Block) (IV : List UInt8) (_hIV : ivLenOk IV.length)
    (A P : List UInt8) (t : Nat) (_ht : tagBytesOk t) : List UInt8 × List UInt8 :=
  let H := ciph (Vector.replicate blockBytes 0)
  let J₀ := j0 H IV
  let C := gctr ciph (inc32 J₀) P
  (C, tagOf ciph H J₀ A C t)

/-- §7.2, Algorithm 5: `GCM-ADₖ(IV, C, A, T)`, with `none` for `FAIL` (steps 1 and 8). -/
public def gcmAd (ciph : Block → Block) (IV : List UInt8) (_hIV : ivLenOk IV.length)
    (A C T : List UInt8) (t : Nat) (_ht : tagBytesOk t) : Option (List UInt8) :=
  let H := ciph (Vector.replicate blockBytes 0)
  let J₀ := j0 H IV
  if T.length = t ∧ tagOf ciph H J₀ A C t = T then some (gctr ciph (inc32 J₀) C) else none

end Spec.Modes
