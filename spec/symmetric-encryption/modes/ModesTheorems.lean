module

public import Modes
public import CeilDivTheorems
public import BlockTheorems
import all Block
import all CeilDiv
import all Modes
import all Endian
import all Notation
import all Padding

/-!
# The parts of NIST SP 800-38A: theorems and examples for `Modes.lean`
-/

namespace Spec.Modes

open Spec.Notation

/-! ## Theorems -/

/-- XOR with the output blocks is its own inverse. -/
public theorem xorOutputBlocks_xorOutputBlocks (O : Nat → Block) (input : List UInt8) :
    xorOutputBlocks O (xorOutputBlocks O input) = input := by
  let keyStream (n : Nat) := (List.range ⌈n / blockBytes⌉).flatMap fun j => (O j).toList
  have e (x : List UInt8) :
      xorOutputBlocks O x = List.zipWith (fun a b : UInt8 => a ⊕ b) x (keyStream x.length) := rfl
  have hkeyStream : input.length ≤ (keyStream input.length).length := by
    have := Spec.le_ceilDiv_mul input.length blockBytes (by decide)
    simp only [keyStream, List.length_flatMap, Vector.length_toList, List.map_const',
      List.sum_replicate_nat, List.length_range]
    simp only [blockBytes] at this ⊢
    omega
  have hlength : (xorOutputBlocks O input).length = input.length := by
    rw [e, List.length_zipWith]
    omega
  rw [e (xorOutputBlocks O input), hlength, e input]
  apply List.ext_getElem (by simp only [List.length_zipWith]; omega)
  intro i _ _
  simp [UInt8.xor_assoc]

/-- The output of `xorOutputBlocks` is as long as its input. -/
public theorem length_xorOutputBlocks (O : Nat → Block) (input : List UInt8) :
    (xorOutputBlocks O input).length = input.length := by
  have := Spec.le_ceilDiv_mul input.length blockBytes (by decide)
  simp only [xorOutputBlocks, List.length_zipWith, List.length_flatMap, Vector.length_toList,
    List.map_const', List.sum_replicate_nat, List.length_range]
  simp only [blockBytes] at this ⊢
  omega

/-! ## Examples -/

-- Appendix B.1: at `m = b` the carry goes into the upper bytes, at `m = 4` it is dropped.
example : incBytes 16 (List.replicate 12 0 ++ List.replicate 4 0xff)
      = List.replicate 11 0 ++ [1] ++ List.replicate 4 0
    ∧ incBytes 4 (List.replicate 12 0 ++ List.replicate 4 0xff) = List.replicate 16 0
    ∧ incBytes 16 (List.replicate 16 0xff) = List.replicate 16 0 := by
  decide

end Spec.Modes
