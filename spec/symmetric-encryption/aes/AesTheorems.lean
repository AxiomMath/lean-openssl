module

public import Aes
public import Byte

public import ByteTheorems
public import BlockTheorems
import all Aes
import all Block
import all Byte
import all Notation
/-!
# AES: theorems and examples for `Aes.lean`

Sources:
- Examples: Appendices A and B, and the example vectors that Appendix C refers to,
  [AES_Core128](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/AES_Core128.pdf),
  [AES_Core192](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/AES_Core192.pdf)
  and [AES_Core256](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/AES_Core256.pdf)
-/

namespace Spec.Aes

open Spec.Notation

/-! ## The inverse cipher

The theorems check `aes` against its inverse, which the TLS client does not use.

Sources: [FIPS 197](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf):
- `invShiftRows`: §5.3.1, Eq. 5.12
- `invSbox`, `invSubBytes`: §5.3.2, Table 6
- `invMixColumns`: §5.3.3, Eq. 5.13
- `invCipher`: §5.3, Alg. 3
- `invAes`: §5, Eq. 5.1
-/

def invShiftRows (s : State) : State := Vector.ofFn fun c => Vector.ofFn fun r => s[c - r][r]

/-- `INVSBOX({xy})` is in row `x`, column `y` of Table 6. -/
def invSbox (b : UInt8) : UInt8 :=
  let x := Fin.ofNat 16 (b.toNat / 16)
  let y := Fin.ofNat 16 (b.toNat % 16)
  #v[#v[0x52, 0x09, 0x6a, 0xd5, 0x30, 0x36, 0xa5, 0x38, 0xbf, 0x40, 0xa3, 0x9e, 0x81, 0xf3, 0xd7, 0xfb],
     #v[0x7c, 0xe3, 0x39, 0x82, 0x9b, 0x2f, 0xff, 0x87, 0x34, 0x8e, 0x43, 0x44, 0xc4, 0xde, 0xe9, 0xcb],
     #v[0x54, 0x7b, 0x94, 0x32, 0xa6, 0xc2, 0x23, 0x3d, 0xee, 0x4c, 0x95, 0x0b, 0x42, 0xfa, 0xc3, 0x4e],
     #v[0x08, 0x2e, 0xa1, 0x66, 0x28, 0xd9, 0x24, 0xb2, 0x76, 0x5b, 0xa2, 0x49, 0x6d, 0x8b, 0xd1, 0x25],
     #v[0x72, 0xf8, 0xf6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xd4, 0xa4, 0x5c, 0xcc, 0x5d, 0x65, 0xb6, 0x92],
     #v[0x6c, 0x70, 0x48, 0x50, 0xfd, 0xed, 0xb9, 0xda, 0x5e, 0x15, 0x46, 0x57, 0xa7, 0x8d, 0x9d, 0x84],
     #v[0x90, 0xd8, 0xab, 0x00, 0x8c, 0xbc, 0xd3, 0x0a, 0xf7, 0xe4, 0x58, 0x05, 0xb8, 0xb3, 0x45, 0x06],
     #v[0xd0, 0x2c, 0x1e, 0x8f, 0xca, 0x3f, 0x0f, 0x02, 0xc1, 0xaf, 0xbd, 0x03, 0x01, 0x13, 0x8a, 0x6b],
     #v[0x3a, 0x91, 0x11, 0x41, 0x4f, 0x67, 0xdc, 0xea, 0x97, 0xf2, 0xcf, 0xce, 0xf0, 0xb4, 0xe6, 0x73],
     #v[0x96, 0xac, 0x74, 0x22, 0xe7, 0xad, 0x35, 0x85, 0xe2, 0xf9, 0x37, 0xe8, 0x1c, 0x75, 0xdf, 0x6e],
     #v[0x47, 0xf1, 0x1a, 0x71, 0x1d, 0x29, 0xc5, 0x89, 0x6f, 0xb7, 0x62, 0x0e, 0xaa, 0x18, 0xbe, 0x1b],
     #v[0xfc, 0x56, 0x3e, 0x4b, 0xc6, 0xd2, 0x79, 0x20, 0x9a, 0xdb, 0xc0, 0xfe, 0x78, 0xcd, 0x5a, 0xf4],
     #v[0x1f, 0xdd, 0xa8, 0x33, 0x88, 0x07, 0xc7, 0x31, 0xb1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xec, 0x5f],
     #v[0x60, 0x51, 0x7f, 0xa9, 0x19, 0xb5, 0x4a, 0x0d, 0x2d, 0xe5, 0x7a, 0x9f, 0x93, 0xc9, 0x9c, 0xef],
     #v[0xa0, 0xe0, 0x3b, 0x4d, 0xae, 0x2a, 0xf5, 0xb0, 0xc8, 0xeb, 0xbb, 0x3c, 0x83, 0x53, 0x99, 0x61],
     #v[0x17, 0x2b, 0x04, 0x7e, 0xba, 0x77, 0xd6, 0x26, 0xe1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0c, 0x7d]][x][y]

def invSubBytes (s : State) : State := s.map (·.map invSbox)

def invMixColumns (s : State) : State := s.map (mulMatrix #v[0x0e, 0x09, 0x0d, 0x0b])

/-- The loop runs over the rounds `Nr − 1, …, 1`. -/
def invCipher (Nr : Nat) (w : Vector Word (4 * (Nr + 1))) (input : Vector UInt8 16) :
    Vector UInt8 16 := Id.run do
  let mut state := inputToState input
  state := addRoundKey state (roundKey w (Fin.last Nr))
  for round in ((List.finRange (Nr + 1)).extract 1 Nr).reverse do
    state := invShiftRows state
    state := invSubBytes state
    state := addRoundKey state (roundKey w round)
    state := invMixColumns state
  state := invShiftRows state
  state := invSubBytes state
  state := addRoundKey state (roundKey w 0)
  return stateToOutput state

public def invAes (Nk : Nat) (key : Vector UInt8 (4 * Nk)) (input : Vector UInt8 16)
    (hNk : ValidNk Nk := by decide) : Vector UInt8 16 :=
  invCipher (Nr Nk) (keyExpansion Nk key hNk) input

/-! ## Theorems -/

/-- Under each key, `invAes` undoes `aes` and `aes` undoes `invAes`. -/
public theorem invAes_aes {Nk : Nat} (key : Vector UInt8 (4 * Nk)) (hNk : ValidNk Nk) :
    (∀ x, invAes Nk key (aes Nk key x hNk) hNk = x) ∧
      ∀ y, aes Nk key (invAes Nk key y hNk) hNk = y := by
  -- Table 6 inverts Table 4.
  have hSbox : ∀ b, invSbox (sbox b) = b ∧ sbox (invSbox b) = b := by
    intro b
    have := Spec.Byte.of_all_bytes
      (p := fun b => invSbox (sbox b) == b && sbox (invSbox b) == b) (by decide +kernel) b
    simpa using this
  have hSub : ∀ s, invSubBytes (subBytes s) = s ∧ subBytes (invSubBytes s) = s := by
    intro s
    constructor <;> ext c hc r hr <;> simp [subBytes, invSubBytes, hSbox]
  have hShift : ∀ s, invShiftRows (shiftRows s) = s ∧ shiftRows (invShiftRows s) = s := by
    have : ∀ c r : Fin 4, c - r + r = c ∧ c + r - r = c := by decide
    intro s
    constructor <;> ext c hc r hr <;> simp [shiftRows, invShiftRows, this]
  -- `b • c` is linear in `c`, so the matrices of `mixColumns` and `invMixColumns` need only be
  -- checked on the words with one non-zero byte.
  have hMul : ∀ a c d : UInt8, a ∙ (c ⊕ d) = (a ∙ c ⊕ a ∙ d) := by
    intro a c d
    have : ∀ (l : List Nat) (s t : UInt8),
        l.foldl (fun sum i => if bit (c ⊕ d) i then sum ⊕ Nat.repeat xtimes i a else sum)
            (s ⊕ t) =
          (l.foldl (fun sum i => if bit c i then sum ⊕ Nat.repeat xtimes i a else sum) s ⊕
            l.foldl (fun sum i => if bit d i then sum ⊕ Nat.repeat xtimes i a else sum) t) := by
      intro l
      induction l with
      | nil => intro s t; rfl
      | cons i l ih =>
        intro s t
        simp only [List.foldl_cons]
        rw [← ih]
        congr 1
        simp only [bit, UInt8.toNat_xor, Nat.testBit_xor]
        rcases Bool.eq_false_or_eq_true (c.toNat.testBit i) with hc | hc <;>
          rcases Bool.eq_false_or_eq_true (d.toNat.testBit i) with hd | hd <;>
          simp only [hc, hd, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ite_false, ite_true] <;>
          first
          | rfl
          | (rw [UInt8.xor_assoc]; done)
          | (rw [UInt8.xor_assoc, UInt8.xor_comm t, ← UInt8.xor_assoc]; done)
          | rw [UInt8.xor_assoc s, ← UInt8.xor_assoc (Nat.repeat xtimes i a) t,
              UInt8.xor_comm (Nat.repeat xtimes i a) t, UInt8.xor_assoc t, UInt8.xor_self,
              UInt8.xor_zero]
    have h := this (List.range 8) 0 0
    rw [UInt8.xor_zero] at h
    exact h
  have hMatrix : ∀ a u v : Word, mulMatrix a (u ⊕ v) = (mulMatrix a u ⊕ mulMatrix a v) := by
    intro a u v
    ext i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp [mulMatrix, hMul, Vector.xor_eq_zipWith] <;> ac_rfl
  have hLinear : ∀ f g : UInt8 → Word, (∀ a b, f (a ⊕ b) = (f a ⊕ f b)) →
      (∀ a b, g (a ⊕ b) = (g a ⊕ g b)) →
      ([0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80].all fun m => f m == g m) = true →
      ∀ x, f x = g x := by
    intro f g hf hg hfg x
    have h := Spec.Byte.of_all_bytes (p := fun x =>
      x == ((x &&& 0x01) ^^^ (x &&& 0x02) ^^^ (x &&& 0x04) ^^^ (x &&& 0x08) ^^^ (x &&& 0x10) ^^^
        (x &&& 0x20) ^^^ (x &&& 0x40) ^^^ (x &&& 0x80)) &&
      [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80].all fun m => x &&& m == 0 || x &&& m == m)
      (by decide +kernel) x
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h hfg
    obtain ⟨hx, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hfg
    have e1 : f (x &&& 0x01) = g (x &&& 0x01) := by rcases h1 with h | h <;> rw [h] <;> assumption
    have e2 : f (x &&& 0x02) = g (x &&& 0x02) := by rcases h2 with h | h <;> rw [h] <;> assumption
    have e3 : f (x &&& 0x04) = g (x &&& 0x04) := by rcases h3 with h | h <;> rw [h] <;> assumption
    have e4 : f (x &&& 0x08) = g (x &&& 0x08) := by rcases h4 with h | h <;> rw [h] <;> assumption
    have e5 : f (x &&& 0x10) = g (x &&& 0x10) := by rcases h5 with h | h <;> rw [h] <;> assumption
    have e6 : f (x &&& 0x20) = g (x &&& 0x20) := by rcases h6 with h | h <;> rw [h] <;> assumption
    have e7 : f (x &&& 0x40) = g (x &&& 0x40) := by rcases h7 with h | h <;> rw [h] <;> assumption
    have e8 : f (x &&& 0x80) = g (x &&& 0x80) := by rcases h8 with h | h <;> rw [h] <;> assumption
    rw [hx, hf, hf, hf, hf, hf, hf, hf, hg, hg, hg, hg, hg, hg, hg, e1, e2, e3, e4, e5, e6, e7, e8]
  let e (j : Fin 4) (x : UInt8) : Word := Vector.ofFn fun i => if i = j then x else 0
  have he : ∀ j a b, e j (a ⊕ b) = (e j a ⊕ e j b) := by
    intro j a b
    ext i hi
    simp only [e, Vector.xor_eq_zipWith, Vector.getElem_zipWith, Vector.getElem_ofFn]
    split <;> simp
  have hWord : ∀ v : Word,
      mulMatrix #v[0x0e, 0x09, 0x0d, 0x0b] (mulMatrix #v[0x02, 0x01, 0x01, 0x03] v) = v ∧
        mulMatrix #v[0x02, 0x01, 0x01, 0x03] (mulMatrix #v[0x0e, 0x09, 0x0d, 0x0b] v) = v := by
    have hByte : ∀ j x,
        mulMatrix #v[0x0e, 0x09, 0x0d, 0x0b] (mulMatrix #v[0x02, 0x01, 0x01, 0x03] (e j x)) = e j x ∧
          mulMatrix #v[0x02, 0x01, 0x01, 0x03] (mulMatrix #v[0x0e, 0x09, 0x0d, 0x0b] (e j x)) =
            e j x := by
      intro j x
      constructor
      · refine hLinear (fun x => mulMatrix #v[0x0e, 0x09, 0x0d, 0x0b]
          (mulMatrix #v[0x02, 0x01, 0x01, 0x03] (e j x))) (e j)
          (fun a b => by simp only [he, hMatrix]) (he j) ?_ x
        revert j
        simp only [e]
        decide +kernel
      · refine hLinear (fun x => mulMatrix #v[0x02, 0x01, 0x01, 0x03]
          (mulMatrix #v[0x0e, 0x09, 0x0d, 0x0b] (e j x))) (e j)
          (fun a b => by simp only [he, hMatrix]) (he j) ?_ x
        revert j
        simp only [e]
        decide +kernel
    intro v
    have hv : v = (e 0 v[0] ⊕ e 1 v[1] ⊕ e 2 v[2] ⊕ e 3 v[3]) := by
      ext i hi
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [e, Vector.xor_eq_zipWith]
    rw [hv]
    simp only [hMatrix, hByte, and_self]
  have hMix : ∀ s, invMixColumns (mixColumns s) = s ∧ mixColumns (invMixColumns s) = s := by
    intro s
    constructor <;> ext c hc r hr <;> simp [mixColumns, invMixColumns, hWord]
  have hKey : ∀ s k, addRoundKey (addRoundKey s k) k = s := by
    intro s k
    ext c hc r hr
    simp [addRoundKey, Vector.xor_eq_zipWith, UInt8.xor_assoc]
  have hState : ∀ s, inputToState (stateToOutput s) = s := by
    intro s
    ext c hc r hr
    simp only [inputToState, stateToOutput, Vector.getElem_ofFn]
    congr <;> omega
  have hBlock : ∀ x, stateToOutput (inputToState x) = x := by
    intro x
    ext i hi
    simp only [inputToState, stateToOutput, Vector.getElem_ofFn]
    congr 1
    omega
  -- Alg. 3's loop undoes Alg. 1's, round by round.
  have hLoop : ∀ (w : Vector Word (4 * (Nr Nk + 1))) (l : List (Fin (Nr Nk + 1))) s,
      l.foldr (fun r t => invMixColumns (addRoundKey (invSubBytes (invShiftRows t)) (roundKey w r)))
          (shiftRows (subBytes (l.foldl
            (fun s r => addRoundKey (mixColumns (shiftRows (subBytes s))) (roundKey w r)) s))) =
        shiftRows (subBytes s) ∧
      l.foldl (fun s r => addRoundKey (mixColumns (shiftRows (subBytes s))) (roundKey w r))
          (invSubBytes (invShiftRows (l.foldr
            (fun r t => invMixColumns (addRoundKey (invSubBytes (invShiftRows t)) (roundKey w r)))
              s))) =
        invSubBytes (invShiftRows s) := by
    intro w l
    induction l with
    | nil => intro s; exact ⟨rfl, rfl⟩
    | cons r l ih =>
      intro s
      constructor
      · simp only [List.foldl_cons, List.foldr_cons, (ih _).1, hShift, hSub, hKey, hMix]
      · simp only [List.foldl_cons, List.foldr_cons, hShift, hSub, hKey, hMix, (ih _).2]
  constructor
  · intro x
    simp only [aes, invAes, cipher, invCipher]
    simp [hState, hKey, hLoop, hShift, hSub, hBlock]
  · intro y
    simp only [aes, invAes, cipher, invCipher]
    simp [hState, hKey, hLoop, hShift, hSub, hBlock]

/-! ## Examples -/

/-! Appendix A: the first and the last word of Alg. 2's loop, and for AES-256 the first word of
the branch `Nk > 6 and i mod Nk = 4`. -/

example :
    let key : Vector UInt8 16 := #v[0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6,
                                    0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f, 0x3c]
    let w := keyExpansion 4 key
    w[4] = #v[0xa0, 0xfa, 0xfe, 0x17] ∧ w[43] = #v[0xb6, 0x63, 0x0c, 0xa6] := by
  decide +kernel

example :
    let key : Vector UInt8 24 := #v[0x8e, 0x73, 0xb0, 0xf7, 0xda, 0x0e, 0x64, 0x52,
                                    0xc8, 0x10, 0xf3, 0x2b, 0x80, 0x90, 0x79, 0xe5,
                                    0x62, 0xf8, 0xea, 0xd2, 0x52, 0x2c, 0x6b, 0x7b]
    let w := keyExpansion 6 key
    w[6] = #v[0xfe, 0x0c, 0x91, 0xf7] ∧ w[51] = #v[0x01, 0x00, 0x22, 0x02] := by
  decide +kernel

example :
    let key : Vector UInt8 32 := #v[0x60, 0x3d, 0xeb, 0x10, 0x15, 0xca, 0x71, 0xbe,
                                    0x2b, 0x73, 0xae, 0xf0, 0x85, 0x7d, 0x77, 0x81,
                                    0x1f, 0x35, 0x2c, 0x07, 0x3b, 0x61, 0x08, 0xd7,
                                    0x2d, 0x98, 0x10, 0xa3, 0x09, 0x14, 0xdf, 0xf4]
    let w := keyExpansion 8 key
    w[8] = #v[0x9b, 0xa3, 0x54, 0x11] ∧ w[12] = #v[0xa8, 0xb0, 0x9c, 0x1a]
      ∧ w[59] = #v[0x70, 0x6c, 0x63, 0x1e] := by
  decide +kernel

/-! Appendix B: round 1 transformation by transformation, and the output. -/

example :
    let key : Vector UInt8 16 := #v[0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6,
                                    0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f, 0x3c]
    let input : Vector UInt8 16 := #v[0x32, 0x43, 0xf6, 0xa8, 0x88, 0x5a, 0x30, 0x8d,
                                      0x31, 0x31, 0x98, 0xa2, 0xe0, 0x37, 0x07, 0x34]
    let start : Vector UInt8 16 := #v[0x19, 0x3d, 0xe3, 0xbe, 0xa0, 0xf4, 0xe2, 0x2b,
                                      0x9a, 0xc6, 0x8d, 0x2a, 0xe9, 0xf8, 0x48, 0x08]
    let afterSubBytes : Vector UInt8 16 := #v[0xd4, 0x27, 0x11, 0xae, 0xe0, 0xbf, 0x98, 0xf1,
                                              0xb8, 0xb4, 0x5d, 0xe5, 0x1e, 0x41, 0x52, 0x30]
    let afterShiftRows : Vector UInt8 16 := #v[0xd4, 0xbf, 0x5d, 0x30, 0xe0, 0xb4, 0x52, 0xae,
                                               0xb8, 0x41, 0x11, 0xf1, 0x1e, 0x27, 0x98, 0xe5]
    let afterMixColumns : Vector UInt8 16 := #v[0x04, 0x66, 0x81, 0xe5, 0xe0, 0xcb, 0x19, 0x9a,
                                                0x48, 0xf8, 0xd3, 0x7a, 0x28, 0x06, 0x26, 0x4c]
    let roundKey1 : Vector UInt8 16 := #v[0xa0, 0xfa, 0xfe, 0x17, 0x88, 0x54, 0x2c, 0xb1,
                                          0x23, 0xa3, 0x39, 0x39, 0x2a, 0x6c, 0x76, 0x05]
    let output : Vector UInt8 16 := #v[0x39, 0x25, 0x84, 0x1d, 0x02, 0xdc, 0x09, 0xfb,
                                       0xdc, 0x11, 0x85, 0x97, 0x19, 0x6a, 0x0b, 0x32]
    let w := keyExpansion 4 key
    stateToOutput (addRoundKey (inputToState input) (roundKey w 0)) = start
      ∧ stateToOutput (subBytes (inputToState start)) = afterSubBytes
      ∧ stateToOutput (shiftRows (inputToState afterSubBytes)) = afterShiftRows
      ∧ stateToOutput (mixColumns (inputToState afterShiftRows)) = afterMixColumns
      ∧ stateToOutput (roundKey w 1) = roundKey1
      ∧ aes 4 key input = output := by
  decide +kernel

/-! The example vectors that Appendix C refers to, ECB-AES128, ECB-AES192 and ECB-AES256: the first
block of each. -/

example :
    let key : Vector UInt8 16 := #v[0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6,
                                    0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f, 0x3c]
    let plaintext : Vector UInt8 16 := #v[0x6b, 0xc1, 0xbe, 0xe2, 0x2e, 0x40, 0x9f, 0x96,
                                          0xe9, 0x3d, 0x7e, 0x11, 0x73, 0x93, 0x17, 0x2a]
    let ciphertext : Vector UInt8 16 := #v[0x3a, 0xd7, 0x7b, 0xb4, 0x0d, 0x7a, 0x36, 0x60,
                                           0xa8, 0x9e, 0xca, 0xf3, 0x24, 0x66, 0xef, 0x97]
    aes 4 key plaintext = ciphertext ∧ invAes 4 key ciphertext = plaintext := by
  decide +kernel

example :
    let key : Vector UInt8 24 := #v[0x8e, 0x73, 0xb0, 0xf7, 0xda, 0x0e, 0x64, 0x52,
                                    0xc8, 0x10, 0xf3, 0x2b, 0x80, 0x90, 0x79, 0xe5,
                                    0x62, 0xf8, 0xea, 0xd2, 0x52, 0x2c, 0x6b, 0x7b]
    let plaintext : Vector UInt8 16 := #v[0x6b, 0xc1, 0xbe, 0xe2, 0x2e, 0x40, 0x9f, 0x96,
                                          0xe9, 0x3d, 0x7e, 0x11, 0x73, 0x93, 0x17, 0x2a]
    let ciphertext : Vector UInt8 16 := #v[0xbd, 0x33, 0x4f, 0x1d, 0x6e, 0x45, 0xf2, 0x5f,
                                           0xf7, 0x12, 0xa2, 0x14, 0x57, 0x1f, 0xa5, 0xcc]
    aes 6 key plaintext = ciphertext ∧ invAes 6 key ciphertext = plaintext := by
  decide +kernel

example :
    let key : Vector UInt8 32 := #v[0x60, 0x3d, 0xeb, 0x10, 0x15, 0xca, 0x71, 0xbe,
                                    0x2b, 0x73, 0xae, 0xf0, 0x85, 0x7d, 0x77, 0x81,
                                    0x1f, 0x35, 0x2c, 0x07, 0x3b, 0x61, 0x08, 0xd7,
                                    0x2d, 0x98, 0x10, 0xa3, 0x09, 0x14, 0xdf, 0xf4]
    let plaintext : Vector UInt8 16 := #v[0x6b, 0xc1, 0xbe, 0xe2, 0x2e, 0x40, 0x9f, 0x96,
                                          0xe9, 0x3d, 0x7e, 0x11, 0x73, 0x93, 0x17, 0x2a]
    let ciphertext : Vector UInt8 16 := #v[0xf3, 0xee, 0xd1, 0xbd, 0xb5, 0xd2, 0xa0, 0x3c,
                                           0x06, 0x4b, 0x5a, 0x7e, 0x3d, 0xb1, 0x81, 0xf8]
    aes 8 key plaintext = ciphertext ∧ invAes 8 key ciphertext = plaintext := by
  decide +kernel

end Spec.Aes
