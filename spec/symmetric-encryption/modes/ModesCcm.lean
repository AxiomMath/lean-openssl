module

public import Modes
public import PaddingTheorems
import all Padding

/-!
# CCM

Sources: [NIST SP 800-38C](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf), the 2007 update:
- `macBytesOk`, `nonceLenOk`, `qOfNonceLen`, `payloadLenFitsQ`:
  [Appendix A.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=18)
- `formatB0`: [Appendix A.2.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=19), Tables 1 and 2
- `encodeAadLen`: [Appendix A.2.2](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=19)
- `ctrBlock`: [Appendix A.3](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=20), Tables 3 and 4
- `macOf`: [§6.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=15), steps 1–4, with the formatting of
  Appendices [A.2.2](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=19) and
  [A.2.3](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=20)
- `ccmEncrypt`: [§6.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=15) (generation-encryption)
- `ccmDecrypt`: [§6.2](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=16) (decryption-verification)

A.1's limit `a < 2⁶⁴` is not checked: past it, the encoding of `a` wraps.
-/

namespace Spec.Modes

open Spec.Notation
open Spec.Block (vectorChunks)
open Spec.Endian (beFixedBytes)

/-- A.1: `t ∈ {4, 6, 8, 10, 12, 14, 16}`, the MAC length in bytes. -/
public def macBytesOk (t : Nat) : Bool := [4, 6, 8, 10, 12, 14, 16].contains t

/-- A.1: `n ∈ {7, …, 13}`, the nonce length in bytes. -/
public def nonceLenOk (n : Nat) : Bool := 7 ≤ n && n ≤ 13

/-- A.1: `n + q = 15`. -/
public def qOfNonceLen (n : Nat) : Nat := 15 - n

/-- A.1: `p < 2⁸ᑫ`, for a payload of `p` bytes. -/
public def payloadLenFitsQ (q p : Nat) : Bool := p < 2 ^ (8 * q)

/-- A.2.1: `B₀ = Flags ‖ N ‖ [p]₈q`, with Table 1's flags `Adata`, `[(t-2)/2]₃` and `[q-1]₃`. -/
def formatB0 (N : List UInt8) (hN : nonceLenOk N.length) (t p a : Nat) : Block :=
  let q := qOfNonceLen N.length
  let flags := UInt8.ofNat ((if a == 0 then 0 else 64) + 8 * ((t - 2) / 2) + (q - 1))
  ⟨(flags :: N ++ beFixedBytes q (Fin.ofNat _ p)).toArray, by
    simp [nonceLenOk] at hN
    simp [q, qOfNonceLen, Spec.Endian.length_beFixedBytes, blockBytes]; omega⟩

/-- A.2.2: the encoding of `a`, none for `a = 0`. -/
def encodeAadLen (a : Nat) : List UInt8 :=
  if a == 0 then []
  else if h : a < 2 ^ 16 - 2 ^ 8 then beFixedBytes 2 ⟨a, Nat.lt_trans h (by decide)⟩
  else if h : a < 2 ^ 32 then 0xff :: 0xfe :: beFixedBytes 4 ⟨a, Nat.lt_of_lt_of_le h (by decide)⟩
  else 0xff :: 0xff :: beFixedBytes 8 (Fin.ofNat _ a)

/-- A.3: `Ctrᵢ = Flags ‖ N ‖ [i]₈q`, with Table 4's flags `[q-1]₃`. -/
def ctrBlock (N : List UInt8) (hN : nonceLenOk N.length) (i : Nat) : Block :=
  let q := qOfNonceLen N.length
  ⟨(UInt8.ofNat (q - 1) :: N ++ beFixedBytes q (Fin.ofNat _ i)).toArray, by
    simp [nonceLenOk] at hN
    simp [q, qOfNonceLen, Spec.Endian.length_beFixedBytes, blockBytes]; omega⟩

/-- §6.1 steps 1–4: `Y₀ = CIPHₖ(B₀)`, `Yᵢ = CIPHₖ(Bᵢ ⊕ Yᵢ₋₁)`, `T = MSB_Tlen(Yᵣ)`. -/
def macOf (ciph : Block → Block) (N : List UInt8) (hN : nonceLenOk N.length) (A P : List UInt8)
    (t : Nat) : List UInt8 :=
  let encodedA := encodeAadLen A.length ++ A
  let B := vectorChunks blockBytes
    (encodedA ++ Spec.zeroPad blockBytes 0 encodedA ++ (P ++ Spec.zeroPad blockBytes 0 P)) (by
      have h1 := Spec.length_append_zeroPad_mod (k := blockBytes) (by decide) 0 encodedA
      have h2 := Spec.length_append_zeroPad_mod (k := blockBytes) (by decide) 0 P
      simp only [List.length_append, blockBytes] at h1 h2 ⊢
      omega)
  (B.foldl (fun Y Bi => ciph (Bi ⊕ Y)) (ciph (formatB0 N hN t P.length A.length))).toList.take t

/-- §6.1: `Sⱼ = CIPHₖ(Ctrⱼ)` and `C = (P ⊕ MSB_Plen(S₁ ‖ S₂ ‖ …)) ‖ (T ⊕ MSB_Tlen(S₀))`. -/
public def ccmEncrypt (ciph : Block → Block) (N : List UInt8) (hN : nonceLenOk N.length)
    (A P : List UInt8) (_hP : payloadLenFitsQ (qOfNonceLen N.length) P.length) (t : Nat)
    (_ht : macBytesOk t) : List UInt8 :=
  let S (j : Nat) := ciph (ctrBlock N hN j)
  xorOutputBlocks (fun j => S (j + 1)) P
    ++ List.zipWith (fun a b : UInt8 => a ⊕ b) (macOf ciph N hN A P t) (S 0).toList

/-- §6.2: `P = MSB_Plen(C) ⊕ MSB_Plen(S₁ ‖ S₂ ‖ …)` and `T = LSB_Tlen(C) ⊕ MSB_Tlen(S₀)`, with
`none` for `INVALID`. -/
public def ccmDecrypt (ciph : Block → Block) (N : List UInt8) (hN : nonceLenOk N.length)
    (A C : List UInt8) (t : Nat) (_ht : macBytesOk t) : Option (List UInt8) :=
  let S (j : Nat) := ciph (ctrBlock N hN j)
  -- OpenSSL deviates from SP 800-38C §6.2 step 1: it accepts Clen = Tlen and verifies the
  -- tag. This permits the empty payload described in §5.3, footnote **.
  if C.length < t then none
  else
    let Plen := C.length - t
    let P := xorOutputBlocks (fun j => S (j + 1)) (C.take Plen)
    let T := List.zipWith (fun a b : UInt8 => a ⊕ b) (C.drop Plen) (S 0).toList
    if payloadLenFitsQ (qOfNonceLen N.length) Plen = true ∧ T = macOf ciph N hN A P t then some P
    else none

end Spec.Modes
