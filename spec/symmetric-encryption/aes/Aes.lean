module

public import Block
public import Notation

/-!
# AES

Sources: [FIPS 197](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf), the 2023
update:
- `bit`: [§3.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=13)
- `Word`, `State`: [§3.4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=14),
  [§3.5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=15)
- `inputToState`, `stateToOutput`: [§3.4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=14),
  Eqs. 3.6, 3.7
- `xtimes`, `mul`: [§4.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=16), Eqs. 4.5–4.7
- `mulMatrix`: [§4.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=17), Eq. 4.8
- `ValidNk`, `Nr`: [§5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=19), Table 3
- `sbox`, `subBytes`: [§5.1.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=21), Table 4
- `shiftRows`: [§5.1.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=22), Eq. 5.5
- `mixColumns`: [§5.1.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=23), Eq. 5.6
- `addRoundKey`: [§5.1.4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=24), Eq. 5.9
- `roundKey`, `cipher`: [§5.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=20), Alg. 1
- `rotWord`, `subWord`, `rcon`, `keyExpansion`: [§5.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=25),
  Eqs. 5.10, 5.11, Table 5, Alg. 2
- `aes`: [§5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=19), Eq. 5.1
-/

namespace Spec.Aes

open Spec.Notation

/-- Whether `bᵢ = 1` in the byte `{b₇ b₆ b₅ b₄ b₃ b₂ b₁ b₀}`. -/
public def bit (b : UInt8) (i : Nat) : Bool := b.toNat.testBit i

abbrev Word := Vector UInt8 4

/-- The state as its four columns (§3.5): `s[c][r]` is the standard's `s[r, c]`. -/
abbrev State := Vector Word 4

def inputToState (input : Vector UInt8 16) : State :=
  Vector.ofFn fun c => Vector.ofFn fun r => input[r.val + 4 * c.val]

def stateToOutput (s : State) : Vector UInt8 16 :=
  Vector.ofFn fun i => s[i.val / 4][i.val % 4]

public def xtimes (b : UInt8) : UInt8 :=
  if bit b 7 then (b <<< 1) ⊕ 0x1b else b <<< 1

/-- `b • c`: the sum of `b • xⁱ = XTIMESⁱ(b)` over the bits `cᵢ = 1` of `c`. -/
public def mul (b c : UInt8) : UInt8 :=
  (List.range 8).foldl (fun sum i => if bit c i then sum ⊕ Nat.repeat xtimes i b else sum) 0

/-- FIPS 197's `•`, which is not core's `•`. -/
scoped infixl:70 " ∙ " => mul

/-- The product of the fixed matrix with entries from `a` and the word `b`. -/
def mulMatrix (a b : Word) : Word :=
  #v[a[0] ∙ b[0] ⊕ a[3] ∙ b[1] ⊕ a[2] ∙ b[2] ⊕ a[1] ∙ b[3],
     a[1] ∙ b[0] ⊕ a[0] ∙ b[1] ⊕ a[3] ∙ b[2] ⊕ a[2] ∙ b[3],
     a[2] ∙ b[0] ⊕ a[1] ∙ b[1] ⊕ a[0] ∙ b[2] ⊕ a[3] ∙ b[3],
     a[3] ∙ b[0] ⊕ a[2] ∙ b[1] ⊕ a[1] ∙ b[2] ⊕ a[0] ∙ b[3]]

/-- AES-128, AES-192 and AES-256 have keys of `Nk = 4`, `6` and `8` words. -/
public abbrev ValidNk (Nk : Nat) : Prop := Nk = 4 ∨ Nk = 6 ∨ Nk = 8

/-- `Nr = 10`, `12` and `14` for `Nk = 4`, `6` and `8`. -/
def Nr (Nk : Nat) : Nat := Nk + 6

/-- `SBOX({xy})` is in row `x`, column `y` of Table 4. -/
public def sbox (b : UInt8) : UInt8 :=
  let x := Fin.ofNat 16 (b.toNat / 16)
  let y := Fin.ofNat 16 (b.toNat % 16)
  #v[#v[0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76],
     #v[0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0],
     #v[0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15],
     #v[0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75],
     #v[0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84],
     #v[0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf],
     #v[0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8],
     #v[0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2],
     #v[0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73],
     #v[0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb],
     #v[0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79],
     #v[0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08],
     #v[0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a],
     #v[0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e],
     #v[0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf],
     #v[0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]][x][y]

def subBytes (s : State) : State := s.map (·.map sbox)

def shiftRows (s : State) : State := Vector.ofFn fun c => Vector.ofFn fun r => s[c + r][r]

def mixColumns (s : State) : State := s.map (mulMatrix #v[0x02, 0x01, 0x01, 0x03])

def addRoundKey (s k : State) : State := s ⊕ k

/-- `w[4 * round..4 * round + 3]`. -/
def roundKey {Nr : Nat} (w : Vector Word (4 * (Nr + 1))) (round : Fin (Nr + 1)) : State :=
  #v[w[4 * round.val], w[4 * round.val + 1], w[4 * round.val + 2], w[4 * round.val + 3]]

/-- The loop runs over the rounds `1, …, Nr − 1`. -/
def cipher (Nr : Nat) (w : Vector Word (4 * (Nr + 1))) (input : Vector UInt8 16) :
    Vector UInt8 16 := Id.run do
  let mut state := inputToState input
  state := addRoundKey state (roundKey w 0)
  for round in (List.finRange (Nr + 1)).extract 1 Nr do
    state := subBytes state
    state := shiftRows state
    state := mixColumns state
    state := addRoundKey state (roundKey w round)
  state := subBytes state
  state := shiftRows state
  state := addRoundKey state (roundKey w (Fin.last Nr))
  return stateToOutput state

def rotWord (a : Word) : Word := #v[a[1], a[2], a[3], a[0]]

def subWord (a : Word) : Word := a.map sbox

/-- The left-most byte is `x^(j−1)`: `XTIMES` applied `j − 1` times to `{01}`. -/
def rcon (j : Nat) : Word := #v[Nat.repeat xtimes (j - 1) 0x01, 0x00, 0x00, 0x00]

def keyExpansion (Nk : Nat) (key : Vector UInt8 (4 * Nk)) (hNk : ValidNk Nk := by decide) :
    Vector Word (4 * (Nr Nk + 1)) :=
  words (4 * (Nr Nk + 1))
where
  /-- `w[0], …, w[n − 1]`. -/
  words : (n : Nat) → Vector Word n
  | 0 => #v[]
  | i + 1 =>
    let w := words i
    if h : i < Nk then
      w.push #v[key[4 * i], key[4 * i + 1], key[4 * i + 2], key[4 * i + 3]]
    else
      let temp := w[i - 1]
      let temp :=
        if i % Nk = 0 then subWord (rotWord temp) ⊕ rcon (i / Nk)
        else if Nk > 6 ∧ i % Nk = 4 then subWord temp
        else temp
      w.push (w[i - Nk] ⊕ temp)

/-- AES-128, AES-192 or AES-256, for `Nk = 4`, `6` or `8`. -/
public def aes (Nk : Nat) (key : Vector UInt8 (4 * Nk)) (input : Vector UInt8 16)
    (hNk : ValidNk Nk := by decide) : Vector UInt8 16 :=
  cipher (Nr Nk) (keyExpansion Nk key hNk) input

end Spec.Aes
