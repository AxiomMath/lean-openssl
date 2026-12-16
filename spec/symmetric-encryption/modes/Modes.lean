module

public import Block
public import Endian
public import EndianTheorems
public import Notation
public import CeilDiv

/-!
# The parts of NIST SP 800-38A that GCM and CCM use

Sources: [NIST SP 800-38A](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38a.pdf), for a block cipher with
`b = 128`:
- `blockBytes`, `Block`: [§5.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38a.pdf#page=14)
- `xorOutputBlocks`: the last steps of [§6.4](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38a.pdf#page=20) and
  [§6.5](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38a.pdf#page=22), with `MSBᵤ(Oₙ)` for a short last block
- `incBytes`: [Appendix B.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38a.pdf#page=25), the standard
  incrementing function
-/

namespace Spec.Modes

open Spec.Notation
open Spec.Endian (beFixedBytes beValue)

/-- `b = 128` bits: 16 bytes. -/
public abbrev blockBytes : Nat := 16

public abbrev Block := Vector UInt8 blockBytes

/-- `Cⱼ = Pⱼ ⊕ Oⱼ` and `Cₙ* = Pₙ* ⊕ MSBᵤ(Oₙ)`, where `O j` is `Oⱼ₊₁`. -/
public def xorOutputBlocks (O : Nat → Block) (input : List UInt8) : List UInt8 :=
  List.zipWith (fun a b : UInt8 => a ⊕ b) input
    ((List.range ⌈input.length / blockBytes⌉).flatMap fun j => (O j).toList)

/-- Appendix B.1: add one to the last `m` bytes of `X`, as an integer modulo `2⁸ᵐ`. -/
public def incBytes (m : Nat) (X : List UInt8) : List UInt8 :=
  X.take (X.length - m)
    ++ beFixedBytes m (Fin.ofNat (UInt8.size ^ m) (beValue (X.drop (X.length - m)) + 1))

end Spec.Modes
