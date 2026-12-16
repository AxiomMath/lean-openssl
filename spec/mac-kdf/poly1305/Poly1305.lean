module

public import Endian
public import EndianTheorems
public import Notation
public import CeilDiv

/-!
# Poly1305

Sources: [RFC 8439 §2.5.1](https://www.rfc-editor.org/rfc/rfc8439#section-2.5.1), the pseudocode
of [§2.5](https://www.rfc-editor.org/rfc/rfc8439#section-2.5). Examples:
[§2.5.2](https://www.rfc-editor.org/rfc/rfc8439#section-2.5.2) and
[Appendix A.3](https://www.rfc-editor.org/rfc/rfc8439#appendix-A.3), test vectors #1 and #5–#11.
-/

namespace Spec.Poly1305

open Spec.Notation
open Spec.Endian (leValue leFixedBytes)

public def clamp (r : Nat) : Nat := r &&& 0x0ffffffc0ffffffc0ffffffc0fffffff

def p : Nat := 2 ^ 130 - 5

/-- `r = le_bytes_to_num(key[0..15])`, before `clamp(r)`. -/
public def keyR (key : Vector UInt8 32) : Nat := leValue (key.toList.extract 0 16)

/-- `s = le_bytes_to_num(key[16..31])`. -/
public def keyS (key : Vector UInt8 32) : Nat := leValue (key.toList.extract 16 32)

/-- The body of the loop: `n` is the block with the byte `0x01` appended. -/
public def accumulatorStep (r a : Nat) (block : List UInt8) : Nat :=
  let n := leValue (block ‖ [0x01])
  r * (a + n) % p

/-- `num_to_16_le_bytes`: the 128 least significant bits, least significant byte first. -/
public def numberToLittleEndianBytes16 (a : Nat) : Vector UInt8 16 :=
  ⟨(leFixedBytes 16 (Fin.ofNat _ a)).toArray, by simp [Spec.Endian.length_leFixedBytes]⟩

/-- The ranges `key[0..15]` and `key[16..31]` include both ends, but the blocks
`msg[((i-1)*16)..(i*16)]` have 16 bytes. -/
public def poly1305Mac (key : Vector UInt8 32) (msg : List UInt8) : Vector UInt8 16 := Id.run do
  let r := clamp (keyR key)
  let s := keyS key
  let mut a := 0
  for i in List.range' 1 ⌈msg.length / 16⌉ do
    a := accumulatorStep r a (msg.extract ((i - 1) * 16) (i * 16))
  return numberToLittleEndianBytes16 (a + s)

end Spec.Poly1305
