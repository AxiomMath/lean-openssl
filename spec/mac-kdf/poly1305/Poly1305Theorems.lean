module

public import Poly1305
import all Block
import all CeilDiv
import all Endian
import all Notation
import all Poly1305

/-!
# Poly1305: theorems and examples for `Poly1305.lean`
-/

namespace Spec.Poly1305

/-! ## Examples -/

open Spec.Notation
open Spec.Endian (leValue leFixedBytes)

/-! §2.5.2: `s`, the clamped `r`, the accumulator after each of the three blocks, `Acc + s`, and
the tag. -/

example :
    let key : Vector UInt8 32 := #v[0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33,
                                    0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06, 0xa8,
                                    0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd,
                                    0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49, 0xf5, 0x1b]
    -- "Cryptographic Forum Research Group"
    let msg : List UInt8 := [0x43, 0x72, 0x79, 0x70, 0x74, 0x6f, 0x67, 0x72,
                             0x61, 0x70, 0x68, 0x69, 0x63, 0x20, 0x46, 0x6f,
                             0x72, 0x75, 0x6d, 0x20, 0x52, 0x65, 0x73, 0x65,
                             0x61, 0x72, 0x63, 0x68, 0x20, 0x47, 0x72, 0x6f,
                             0x75, 0x70]
    let r := clamp (keyR key)
    keyS key = 0x1bf54941aff6bf4afdb20dfb8a800301
      ∧ r = 0x806d5400e52447c036d555408bed685
      ∧ accumulatorStep r 0 (msg.extract 0 16) = 0x2c88c77849d64ae9147ddeb88e69c83fc
      ∧ accumulatorStep r 0x2c88c77849d64ae9147ddeb88e69c83fc (msg.extract 16 32)
        = 0x2d8adaf23b0337fa7cccfb4ea344b30de
      ∧ accumulatorStep r 0x2d8adaf23b0337fa7cccfb4ea344b30de (msg.extract 32 48)
        = 0x28d31b7caff946c77c8844335369d03a7
      ∧ 0x28d31b7caff946c77c8844335369d03a7 + keyS key = 0x2a927010caf8b2bc2c6365130c11d06a8
      ∧ poly1305Mac key msg = #v[0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6,
                                 0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa9] := by
  decide +kernel

/-! Appendix A.3, test vectors #1 and #5–#9 and the empty message, then #10 and #11. -/

example :
    let low (b : UInt8) : List UInt8 := b :: List.replicate 15 0
    let key (r s : List UInt8) : Vector UInt8 32 := Vector.ofFn fun i => (r ++ s).getD i 0
    let ones : List UInt8 := List.replicate 16 0xff
    (poly1305Mac (Vector.replicate 32 0) (List.replicate 64 0)).toList = List.replicate 16 0
      ∧ (poly1305Mac (key (low 2) (low 0)) ones).toList = low 3
      ∧ (poly1305Mac (key (low 2) ones) (low 2)).toList = low 3
      ∧ (poly1305Mac (key (low 1) (low 0))
          (ones ++ (0xf0 :: List.replicate 15 0xff) ++ low 0x11)).toList = low 5
      ∧ (poly1305Mac (key (low 1) (low 0))
          (ones ++ (0xfb :: List.replicate 15 0xfe) ++ List.replicate 16 0x01)).toList = low 0
      ∧ (poly1305Mac (key (low 2) (low 0)) (0xfd :: List.replicate 15 0xff)).toList
        = 0xfa :: List.replicate 15 0xff
      ∧ (poly1305Mac (key (low 1) (low 7)) []).toList = low 7 := by
  decide +kernel

example :
    let r : List UInt8 := [0x01, 0, 0, 0, 0, 0, 0, 0, 0x04, 0, 0, 0, 0, 0, 0, 0]
    let key : Vector UInt8 32 := Vector.ofFn fun i => (r ++ List.replicate 16 0).getD i 0
    let data : List UInt8 := [0xe3, 0x35, 0x94, 0xd7, 0x50, 0x5e, 0x43, 0xb9, 0, 0, 0, 0, 0, 0, 0, 0,
                              0x33, 0x94, 0xd7, 0x50, 0x5e, 0x43, 0x79, 0xcd, 1, 0, 0, 0, 0, 0, 0, 0]
                             ++ List.replicate 16 0
    (poly1305Mac key (data ++ 0x01 :: List.replicate 15 0)).toList
        = [0x14, 0, 0, 0, 0, 0, 0, 0, 0x55, 0, 0, 0, 0, 0, 0, 0]
      ∧ (poly1305Mac key data).toList = 0x13 :: List.replicate 15 0 := by
  decide +kernel

end Spec.Poly1305
