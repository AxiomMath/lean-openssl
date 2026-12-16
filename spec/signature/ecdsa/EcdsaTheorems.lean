module

public import Ecdsa
public import Asn1Theorems
public import Sha2
public import EcCurveTheorems
import all Ecdsa
import all EcCurve
import all PrimeCurves
import all ZMod
import all Asn1
import all Block
import all Byte
import all CeilDiv
import all Endian
import all Hmac
import all IntegerEncoding
import all Notation
import all Sha2
import all EcCurveTheorems
import all ZModTheorems

/-!
# ECDSA: theorems and examples for `Ecdsa.lean`

Sources:
- Examples: RFC 6979 [Appendix A.1.2](https://www.rfc-editor.org/rfc/rfc6979#appendix-A.1.2),
  [A.1.3](https://www.rfc-editor.org/rfc/rfc6979#appendix-A.1.3) and
  [A.2.5](https://www.rfc-editor.org/rfc/rfc6979#appendix-A.2.5)
-/

namespace Spec.Ecdsa

/-! ## Signing

The theorems below check `verify` against signing, which the TLS client does not do.

Sources:
- [FIPS 186-5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf): `publicFromPrivate`
  (Appendix A.2.1 step 5) and `sign` (§6.4.1 steps 2 and 4–12). The hash value `H` and the nonce
  `k` are inputs.
- `signDer`: FIPS 186-5 §6.4.1 with step 1 (`H = Hash(M)`) and the nonce of Appendix A.3.3; the
  signature as `ECDSA-Sig-Value`
-/

open Spec.Modarith (i2osp bits os2ip)
open Spec.Hmac (hmac)
open Spec.Notation

public def publicFromPrivate (c : Curve) (d : ZMod c.n) : Point c := d • c.G

/-- The signature `(r, s)` of the hash value `H`. -/
public def sign {Hash : HashFunction} (c : Curve) (d : ZMod c.n) (H : Hash.Digest) (k : ZMod c.n) :
    Option (Nat × Nat) :=
  let e : ZMod c.n := bits2int (bits c.n) H.toList
  match (k • c.G).x with
  | none => none
  | some xR =>
    let r : ZMod c.n := xR.val
    let s := k⁻¹ * (e + r * d)
    if r = 0 ∨ s = 0 then none else some (r.val, s.val)

/-!
### The deterministic nonce

Sources, with `q = n`:
- `int2octets`, `bits2octets`: [RFC 6979 §2.3](https://www.rfc-editor.org/rfc/rfc6979#section-2.3)
- `instantiate`, `genT`, `nonceLoop`, `deterministicNonce`:
  [FIPS 186-5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf) Appendix A.3.3, the
  nonce of [RFC 6979 §3.2](https://www.rfc-editor.org/rfc/rfc6979#section-3.2) without its check
  of `r`
-/

/-- `x` as `⌈qlen/8⌉` octets (RFC 6979 §2.3.3). -/
def int2octets (q x : Nat) : Option (List UInt8) := i2osp x ⌈bits q / 8⌉

def bits2octets {H : HashFunction} (q : Nat) (h1 : H.Digest) : Option (List UInt8) :=
  int2octets q (bits2int (bits q) h1.toList % q)

/-- `K` and `V` after FIPS 186-5 Appendix A.3.3 step 1. -/
def instantiate (H : HashFunction) (q x : Nat) (h1 : H.Digest) :
    Option (List UInt8 × List UInt8) := do
  let X ← int2octets q x
  let B ← bits2octets q h1
  let V := List.replicate H.L 0x01
  let K := List.replicate H.L 0x00
  let K := (hmac H K (V ++ [0x00] ++ X ++ B)).toList
  let V := (hmac H K V).toList
  let K := (hmac H K (V ++ [0x01] ++ X ++ B)).toList
  let V := (hmac H K V).toList
  return (K, V)

/-- `V` and `T` after FIPS 186-5 Appendix A.3.3 step 4.2. -/
def genT (H : HashFunction) (q : Nat) (K V T : List UInt8) : List UInt8 × List UInt8 :=
  if 8 * T.length < bits q then
    let V := (hmac H K V).toList
    genT H q K V (T ++ V)
  else (V, T)
termination_by bits q - 8 * T.length
decreasing_by
  have := H.L_pos
  simp only [List.length_append, Vector.length_toList]
  omega

/-- The first accepted candidate `k` of FIPS 186-5 Appendix A.3.3 step 4, or `none` if there is
none. -/
public def nonceLoop (H : HashFunction) (q : Nat) (K V : List UInt8) : Option Nat :=
  let (V, T) := genT H q K V []
  let k := bits2int (bits q) T
  -- OpenSSL deviates from FIPS 186-5 Appendix A.3.3 step 4.4: it also skips `k = 1`.
  if 2 ≤ k && k < q then some k
  else
    let K := (hmac H K (V ++ [0x00])).toList
    nonceLoop H q K (hmac H K V).toList
partial_fixpoint

/-- The nonce `k` of FIPS 186-5 Appendix A.3.3. -/
public def deterministicNonce (H : HashFunction) (c : Curve) (x : ZMod c.n) (h1 : H.Digest) :
    Option Nat := do
  let (K, V) ← instantiate H c.n x.val h1
  nonceLoop H c.n K V

/-- The signature of the message `m`, in DER. -/
public def signDer (H : HashFunction) (c : Curve) (d : ZMod c.n) (m : List UInt8) :
    Option (List UInt8) := do
  let h := H.hash m
  let k ← deterministicNonce H c d h
  -- OpenSSL deviates from FIPS 186-5 §6.4.1 step 11: on `r = 0` it computes the same `k` again
  -- and never stops, in place of failing. Both are `none` here.
  let (r, s) ← sign c d h k
  encodeSigValue r s

/-! ## Theorems -/

/-- `decodeSigValue` reads `(r, s)` from exactly the octets that `encodeSigValue` writes for it. -/
public theorem decodeSigValue_eq_some_iff (bs : List UInt8) (r s : Nat) :
    decodeSigValue bs = some (r, s) ↔ encodeSigValue r s = some bs := by
  open Spec.Asn1 in
  constructor
  · intro h
    unfold decodeSigValue at h
    split at h
    · rename_i t hr
      obtain ⟨hb, rfl⟩ := (readTlv_eq_some_iff _ _ _).mp hr
      have ofInt : ∀ (a : Tlv) (i : Int), int? a = some i → a = intTlv i := by
        intro a i hi
        unfold int? primitive? at hi
        split at hi
        · rename_i hc
          simp only [Option.bind_some] at hi
          split at hi
          · rename_i hmin
            simp only [Option.some.injEq] at hi
            subst hi
            obtain ⟨c, k, n, contents⟩ := a
            obtain ⟨h1, h2, h3⟩ := hc
            simp only at h1 h2 h3 hmin ⊢
            subst h1 h2 h3
            simp [intTlv, Tlv.primitive, hmin]
          · simp at hi
        · simp at hi
      split at h
      · rename_i ri si hseq
        split at h
        · rename_i hnonneg
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          cases hs : sequence? t with
          | none => simp [hs] at hseq
          | some cs =>
            rw [hs] at hseq
            simp only [Option.map_some, Option.some.injEq] at hseq
            obtain ⟨a, b, rfl⟩ : ∃ a b, cs = [a, b] := by
              match cs, hseq with
              | [a, b], _ => exact ⟨a, b, rfl⟩
              | [], h => simp at h
              | [_], h => simp at h
              | _ :: _ :: _ :: _, h => simp at h
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hseq
            obtain ⟨c, k, n, contents⟩ := t
            unfold sequence? Tlv.components at hs
            split at hs
            · rename_i hcn
              split at hs
              · rename_i hk
                obtain ⟨-, hc⟩ := (readTlvs_eq_some_iff _ _).mp hs
                simp only at hcn hk hc hb ⊢
                obtain ⟨rfl, rfl⟩ := hcn
                subst hk
                have ht : (⟨.universal, true, tagSequence, contents⟩ : Tlv) =
                    Tlv.sequence [intTlv ri.toNat, intTlv si.toNat] := by
                  rw [Int.toNat_of_nonneg hnonneg.1, Int.toNat_of_nonneg hnonneg.2,
                    ← ofInt a ri hseq.1, ← ofInt b si hseq.2]
                  simp [Tlv.sequence, Tlv.ofComponents, hc]
                rw [encodeSigValue, ← ht]
                simp [hb]
              · simp at hs
            · simp at hs
        · simp at h
      · simp at h
    · simp at h
  · intro h
    simp only [encodeSigValue] at h
    split at h
    · rename_i hb
      simp only [Option.some.injEq] at h
      subst h
      have hr := (readTlv_eq_some_iff (Tlv.sequence [intTlv r, intTlv s]).encode _ []).mpr
        ⟨hb, by simp⟩
      have hseq := sequence?_sequence [intTlv r, intTlv s] fun x hx => hasLength_of_mem hb hx
      simp [decodeSigValue, hr, hseq, int?_intTlv]
    · simp at h

/-! ## Examples -/

/-! ### Signing and verifying -/

-- RFC 6979 A.2.5: P-256, SHA-256 and the message "sample".
example :
    let x : ZMod p256.n :=
      0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721
    let U : Point p256 := .some 0x60FED4BA255A9D31C961EB74C6356D68C049B8923B61FA6CE669622E60F29FB6
      0x7903FE1008B8BC99A41AE9E95628BC64F2F1B20C2D7E9F5177A3C294D4462299
    let H := (Spec.Sha2.hashFunction .sha256).hash [0x73, 0x61, 0x6d, 0x70, 0x6c, 0x65]
    let k : ZMod p256.n := 0xA6E3C57DD01ABE90086538398355DD4C3B17AA873382B0F24D6129493D8AAD60
    let r := 0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716
    let s := 0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8
    publicFromPrivate p256 x = U ∧ sign p256 x H k = some (r, s) ∧ verify p256 U r s H = true := by
  intro x U H k r s
  refine ⟨?_, ?_, ?_⟩
  · rw [publicFromPrivate, smul_zmod, smul_eq_doubleAndAdd (.inr (by decide +kernel))]
    decide +kernel
  · rw [sign]
    simp (disch := decide +kernel) only [smul_zmod, smul_eq_doubleAndAdd]
    decide +kernel
  · unfold verify verifyWith standardX
    simp (disch := decide +kernel) only [smul_zmod, smul_eq_doubleAndAdd]
    decide +kernel

-- RFC 6979 A.2.7: P-521, SHA-512 and the message "sample". The kernel takes minutes for `xG` and
-- `kG` on P-521, so this checks that `U` is on the curve, and `s` from step 10 of `sign`.
example :
    let x : ZMod p521.n := 0x0FAD06DAA62BA3B25D2FB40133DA757205DE67F5BB0018FEE8C86E1B68C7E75CAA896EB32F1F47C70855836A6D16FCC1466F6D8FBEC67DB89EC0C08B0E996B83538
    let U : Point p521 := .some
      0x1894550D0785932E00EAA23B694F213F8C3121F86DC97A04E5A7167DB4E5BCD371123D46E45DB6B5D5370A7F20FB633155D38FFA16D2BD761DCAC474B9A2F5023A4
      0x0493101C962CD4D2FDDF782285E64584139C2F91B47F87FF82354D6630F746A28A0DB25741B5B34A828008B22ACC23F924FAAFBD4D33F81EA66956DFEAA2BFDFCF5
    let H := (Spec.Sha2.hashFunction .sha512).hash [0x73, 0x61, 0x6d, 0x70, 0x6c, 0x65]
    let k : ZMod p521.n := 0x1DAE2EA071F8110DC26882D4D5EAE0621A3256FC8847FB9022E2B7D28E6F10198B1574FDD03A9053C08A1854A168AA5A57470EC97DD5CE090124EF52A2F7ECBFFD3
    let r : ZMod p521.n := 0x0C328FAFCBD79DD77850370C46325D987CB525569FB63C5D3BC53950E6D4C5F174E25A1EE9017B5D450606ADD152B534931D7D4E8455CC91F9B15BF05EC36E377FA
    let s : ZMod p521.n := 0x0617CCE7CF5064806C467F678D3B4080D6F1CC50AF26CA209417308281B68AF282623EAA63E5B5C0723D8B8C37FF0777B1A20F8CCB1DCCC43997F1EE0E44DA4A67A
    let e : ZMod p521.n := bits2int (Spec.Modarith.bits p521.n) H.toList
    onCurve p521 U = true ∧ k⁻¹ * (e + r * x) = s := by
  decide +kernel

-- `qlen = 5` keeps the leftmost five bits of `18₁₆ = 00011000₂`; a short `b` is kept whole.
example : bits2int 5 [0x18] = 3 ∧ bits2int 256 [0x18] = 0x18
    ∧ bits2int 12 [0xAB, 0xCD] = 0xABC := by
  decide +kernel

-- On `toyCurve`: `(10, 5)` is `(r, n − s)`, `(5, 2)` is not on the curve, and `(8, 1)` gives
-- `R1 = O`.
example :
    let H := (Spec.Sha2.hashFunction .sha256).hash [0x64]
    publicFromPrivate toyCurve 2 = .some 6 3
    ∧ sign toyCurve 2 H 3 = some (10, 14)
    ∧ sign toyCurve 2 H 0 = none
    ∧ verify toyCurve (.some 6 3) 10 14 H = true
    ∧ verify toyCurve (.some 6 3) 10 5 H = true
    ∧ verify toyCurve (.some 6 3) 0 14 H = false
    ∧ verify toyCurve (.some 6 3) 10 19 H = false
    ∧ verify toyCurve (.some 6 3) 9 14 H = false
    ∧ verify toyCurve (.some 5 2) 10 14 H = false
    ∧ verify toyCurve 0 10 1 H = false
    ∧ verify toyCurve (.some 6 3) 8 1 H = false := by
  decide +kernel

/-! ### The deterministic nonce -/

-- RFC 6979 A.1.2: K-163, SHA-256 and the message "sample", with `K` and `V` after step g.
example :
    let q := 0x4000000000000000000020108A2E0CC0D99F8A5EF
    let x := 0x09A4D6792295A7F730FC3F2B49CBC0F62E862272F
    let h1 := (Spec.Sha2.hashFunction .sha256).hash [0x73, 0x61, 0x6d, 0x70, 0x6c, 0x65]
    int2octets q x = some [0x00, 0x9A, 0x4D, 0x67, 0x92, 0x29, 0x5A, 0x7F, 0x73, 0x0F, 0xC3,
      0xF2, 0xB4, 0x9C, 0xBC, 0x0F, 0x62, 0xE8, 0x62, 0x27, 0x2F]
    ∧ bits2octets q h1 = some [0x01, 0x79, 0x5E, 0xDF, 0x0D, 0x54, 0xDB, 0x76, 0x0F, 0x15, 0x6D,
      0x0D, 0xAC, 0x04, 0xC0, 0x32, 0x2B, 0x3A, 0x20, 0x42, 0x24]
    ∧ instantiate (Spec.Sha2.hashFunction .sha256) q x h1
      = some ([0x0C, 0xF2, 0xFE, 0x96, 0xD5, 0x61, 0x9C, 0x9E, 0xF5, 0x3C, 0xB7, 0x41, 0x7D, 0x49,
          0xD3, 0x7E, 0xA6, 0x8A, 0x4F, 0xFE, 0xD0, 0xD7, 0xE6, 0x23, 0xE3, 0x86, 0x89, 0x28, 0x99,
          0x11, 0xBD, 0x57],
        [0x78, 0x34, 0x57, 0xC1, 0xCF, 0x31, 0x48, 0xA8, 0xF2, 0xA9, 0xAE, 0x73, 0xED, 0x47, 0x2F,
          0xA9, 0x8E, 0xD9, 0xCD, 0x92, 0x5D, 0x8E, 0x96, 0x4C, 0xE0, 0x76, 0x4D, 0xEF, 0x3F, 0x84,
          0x2B, 0x9A]) := by
  decide +kernel

-- A.1.2, step h: from `K` and `V` after step g, the first candidate is greater than `q − 1`.
example :
    let q := 0x4000000000000000000020108A2E0CC0D99F8A5EF
    let K : List UInt8 := [0x0C, 0xF2, 0xFE, 0x96, 0xD5, 0x61, 0x9C, 0x9E, 0xF5, 0x3C, 0xB7, 0x41,
      0x7D, 0x49, 0xD3, 0x7E, 0xA6, 0x8A, 0x4F, 0xFE, 0xD0, 0xD7, 0xE6, 0x23, 0xE3, 0x86, 0x89,
      0x28, 0x99, 0x11, 0xBD, 0x57]
    let V : List UInt8 := [0x78, 0x34, 0x57, 0xC1, 0xCF, 0x31, 0x48, 0xA8, 0xF2, 0xA9, 0xAE, 0x73,
      0xED, 0x47, 0x2F, 0xA9, 0x8E, 0xD9, 0xCD, 0x92, 0x5D, 0x8E, 0x96, 0x4C, 0xE0, 0x76, 0x4D,
      0xEF, 0x3F, 0x84, 0x2B, 0x9A]
    bits2int (Spec.Modarith.bits q) (genT (Spec.Sha2.hashFunction .sha256) q K V []).2
      = 0x4982D236F3FFC758838CA6F5E9FEA455106AF3B2B := by
  decide +kernel

-- A.1.2, step h, from the second try on, in its own example to bound the kernel's memory: the
-- second candidate is greater than `q − 1` too, and the third is `k`.
example :
    let q := 0x4000000000000000000020108A2E0CC0D99F8A5EF
    let K : List UInt8 := [0x75, 0xCB, 0x5C, 0x05, 0xB2, 0xA7, 0x8C, 0x3D, 0x81, 0xDF, 0x12, 0xD7,
      0x4D, 0x7B, 0xE0, 0xA0, 0xE9, 0x4A, 0xB1, 0x98, 0x15, 0x78, 0x1D, 0x4D, 0x8E, 0x29, 0x02,
      0xA7, 0x9D, 0x0A, 0x66, 0x99]
    let V : List UInt8 := [0xDC, 0xB9, 0xCA, 0x12, 0x61, 0x07, 0xA9, 0xC2, 0x7C, 0xE7, 0x7B, 0xA5,
      0x8E, 0xA8, 0x71, 0xC8, 0xC9, 0x12, 0xD8, 0x35, 0xEA, 0xDD, 0xC3, 0x05, 0xF2, 0x44, 0x5D,
      0x88, 0xF6, 0x6C, 0x4C, 0x43]
    nonceLoop (Spec.Sha2.hashFunction .sha256) q K V
      = some 0x23AF4074C90A02B3FE61D286D5C87F425E6BDD81B := by
  intro q K V
  unfold nonceLoop nonceLoop
  decide +kernel

-- On `toyCurve`: `k = 7` gives `r = 0`, `k = 9` gives `s = 0`, and from `V = 08₁₆` the loop skips
-- `1`.
example :
    let H := (Spec.Sha2.hashFunction .sha256).hash [0x6d]
    sign toyCurve 1 H 7 = none ∧ sign toyCurve 1 H 9 = none
    ∧ nonceLoop (Spec.Sha2.hashFunction .sha256) 19 [] [0x01] = some 7
    ∧ nonceLoop (Spec.Sha2.hashFunction .sha256) 19 [] [0x6F] = some 9
    ∧ nonceLoop (Spec.Sha2.hashFunction .sha256) 19 [] [0x08] = some 17 := by
  intro H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · unfold nonceLoop; decide +kernel
  · unfold nonceLoop; decide +kernel
  · unfold nonceLoop nonceLoop; decide +kernel

/-! ### X.509 and TLS -/

example : Spec.Asn1.encodeOid [1, 2, 840, 10045, 2, 1] = oidEcPublicKey
    ∧ Spec.Asn1.encodeOid [1, 2, 840, 10045, 3, 1, 7] = oidP256
    ∧ Spec.Asn1.encodeOid [1, 3, 132, 0, 34] = oidP384 := by
  decide +kernel

-- The OIDs of `namedCurves`, in the dotted form of the sources.
example : namedCurves.map (·.1) = [[1, 2, 840, 10045, 3, 1, 7], [1, 3, 132, 0, 34],
      [1, 3, 132, 0, 33], [1, 3, 132, 0, 35], [1, 3, 132, 0, 32], [1, 3, 132, 0, 10],
      [1, 2, 840, 10045, 3, 1, 4], [1, 2, 840, 10045, 3, 1, 5], [1, 2, 840, 10045, 3, 1, 6],
      [1, 3, 36, 3, 3, 2, 8, 1, 1, 5], [1, 3, 36, 3, 3, 2, 8, 1, 1, 6],
      [1, 3, 36, 3, 3, 2, 8, 1, 1, 7], [1, 3, 36, 3, 3, 2, 8, 1, 1, 8],
      [1, 3, 36, 3, 3, 2, 8, 1, 1, 9], [1, 3, 36, 3, 3, 2, 8, 1, 1, 10],
      [1, 3, 36, 3, 3, 2, 8, 1, 1, 11], [1, 3, 36, 3, 3, 2, 8, 1, 1, 12],
      [1, 3, 36, 3, 3, 2, 8, 1, 1, 13], [1, 3, 36, 3, 3, 2, 8, 1, 1, 14],
      [2, 23, 43, 1, 4, 12],
      [1, 3, 132, 0, 6], [1, 3, 132, 0, 7], [1, 3, 132, 0, 28], [1, 3, 132, 0, 29],
      [1, 3, 132, 0, 9], [1, 3, 132, 0, 8], [1, 3, 132, 0, 30], [1, 3, 132, 0, 31],
      [1, 2, 840, 10045, 3, 1, 1], [1, 2, 840, 10045, 3, 1, 2], [1, 2, 840, 10045, 3, 1, 3],
      [1, 3, 36, 3, 3, 2, 8, 1, 1, 1], [1, 3, 36, 3, 3, 2, 8, 1, 1, 2],
      [1, 3, 36, 3, 3, 2, 8, 1, 1, 3], [1, 3, 36, 3, 3, 2, 8, 1, 1, 4], [2, 23, 43, 1, 4, 8],
      [2, 23, 43, 1, 4, 9], [2, 23, 43, 1, 4, 6], [2, 23, 43, 1, 4, 7]].map Spec.Asn1.encodeOid := by
  decide +kernel

-- `wap-wsg-idm-ecid-wtls12` is P-224 and `wap-wsg-idm-ecid-wtls7` is secp160r2; `sect163k1`
-- (`1.3.132.0.1`), over a binary field, is not a named curve here.
example : curveOfOid (Spec.Asn1.encodeOid [2, 23, 43, 1, 4, 12]) = some p224
    ∧ curveOfOid (Spec.Asn1.encodeOid [1, 3, 36, 3, 3, 2, 8, 1, 1, 14]) = some brainpoolP512t1
    ∧ curveOfOid (Spec.Asn1.encodeOid [2, 23, 43, 1, 4, 7]) = some secp160r2
    ∧ curveOfOid (Spec.Asn1.encodeOid [1, 3, 132, 0, 1]) = none := by
  decide +kernel

-- secp256k1's `G` compressed (`gy` is even), with the square root of compiled code.
example : decodePoint secp256k1 [0x02,
      0x79, 0xBE, 0x66, 0x7E, 0xF9, 0xDC, 0xBB, 0xAC, 0x55, 0xA0, 0x62, 0x95, 0xCE, 0x87, 0x0B,
      0x07, 0x02, 0x9B, 0xFC, 0xDB, 0x2D, 0xCE, 0x28, 0xD9, 0x59, 0xF2, 0x81, 0x5B, 0x16, 0xF8,
      0x17, 0x98] = some secp256k1.G := by
  simp only [decodePoint, squareRoot?_eq_squareRootFast]
  decide +kernel

-- On `toyCurve`, where `x = 5` gives `α = 1` with the roots `1` and `16`, and `x = 1` gives
-- `α = 5`, which is not a square: the compressed, hybrid and uncompressed forms of `G`, `O`, and forms
-- that are not points of the curve.
example : decodePoint toyCurve [0x03, 0x05] = some toyCurve.G
    ∧ decodePoint toyCurve [0x02, 0x05] = some (.some 5 16)
    ∧ decodePoint toyCurve [0x07, 0x05, 0x01] = some toyCurve.G
    ∧ decodePoint toyCurve [0x04, 0x05, 0x01] = some toyCurve.G
    ∧ decodePoint toyCurve [0x00] = some 0
    ∧ decodePoint toyCurve [0x06, 0x05, 0x01] = none ∧ decodePoint toyCurve [0x02, 0x01] = none
    ∧ decodePoint toyCurve [0x04, 0x05, 0x02] = none
    ∧ decodePoint toyCurve [0x05, 0x05, 0x01] = none
    ∧ decodePoint toyCurve [0x00, 0x05, 0x01] = none
    ∧ decodePoint toyCurve [0x02, 0x16] = none := by
  decide +kernel

-- RFC 6979 A.1.3: the signature over K-163 in DER.
example :
    let r := 0x113A63990598A3828C407C0F4D2438D990DF99A7F
    let s := 0x1313A2E03F5412DDB296A22E2C455335545672D9F
    let der : List UInt8 := [0x30, 0x2E, 0x02, 0x15, 0x01, 0x13, 0xA6, 0x39, 0x90, 0x59, 0x8A,
      0x38, 0x28, 0xC4, 0x07, 0xC0, 0xF4, 0xD2, 0x43, 0x8D, 0x99, 0x0D, 0xF9, 0x9A, 0x7F, 0x02,
      0x15, 0x01, 0x31, 0x3A, 0x2E, 0x03, 0xF5, 0x41, 0x2D, 0xDB, 0x29, 0x6A, 0x22, 0xE2, 0xC4,
      0x55, 0x33, 0x55, 0x45, 0x67, 0x2D, 0x9F]
    encodeSigValue r s = some der ∧ decodeSigValue der = some (r, s) := by
  decide +kernel

-- On `toyCurve`, the candidates are `26`, `24` and `6`, so the nonce is `k = 6`.
example :
    let H := Spec.Sha2.hashFunction .sha256
    let sig : List UInt8 := [0x30, 0x06, 0x02, 0x01, 0x10, 0x02, 0x01, 0x0C]
    signDer H toyCurve 2 [0x73, 0x61, 0x6d, 0x70, 0x6c, 0x65] = some sig
      ∧ verifyDer H toyCurve (publicFromPrivate toyCurve 2) sig
        [0x73, 0x61, 0x6d, 0x70, 0x6c, 0x65] = true
      ∧ verifyDer H toyCurve (publicFromPrivate toyCurve 2) sig [0x74, 0x65, 0x73, 0x74] = false := by
  intro H sig
  refine ⟨?_, by decide +kernel⟩
  unfold signDer deterministicNonce nonceLoop nonceLoop nonceLoop
  decide +kernel

-- Not a signature value: a non-minimal INTEGER, a long form of a short length, an octet after
-- the value, a negative `s`, one INTEGER.
example : decodeSigValue [0x30, 0x07, 0x02, 0x02, 0x00, 0x05, 0x02, 0x01, 0x03] = none
    ∧ decodeSigValue [0x30, 0x81, 0x06, 0x02, 0x01, 0x05, 0x02, 0x01, 0x03] = none
    ∧ decodeSigValue [0x30, 0x06, 0x02, 0x01, 0x05, 0x02, 0x01, 0x03, 0x00] = none
    ∧ decodeSigValue [0x30, 0x06, 0x02, 0x01, 0x05, 0x02, 0x01, 0xFF] = none
    ∧ decodeSigValue [0x30, 0x03, 0x02, 0x01, 0x05] = none := by
  decide +kernel

end Spec.Ecdsa

/-! ## `G` is on the curve, and `n` is its order on P-256 and P-384 -/

namespace Spec.Ecdsa

/-- P-256's `G` is on the curve. -/
public theorem p256_generator_onCurve : onCurve p256 p256.G = true := by
  decide +kernel

/-- P-384's `G` is on the curve. -/
public theorem p384_generator_onCurve : onCurve p384 p384.G = true := by
  decide +kernel

/-- P-224's `G` is on the curve. -/
public theorem p224_generator_onCurve : onCurve p224 p224.G = true := by
  decide +kernel

/-- P-521's `G` is on the curve. -/
public theorem p521_generator_onCurve : onCurve p521 p521.G = true := by
  decide +kernel

/-- secp224k1's `G` is on the curve. -/
public theorem secp224k1_generator_onCurve : onCurve secp224k1 secp224k1.G = true := by
  decide +kernel

/-- secp256k1's `G` is on the curve. -/
public theorem secp256k1_generator_onCurve : onCurve secp256k1 secp256k1.G = true := by
  decide +kernel

/-- prime239v1's `G` is on the curve. -/
public theorem prime239v1_generator_onCurve : onCurve prime239v1 prime239v1.G = true := by
  decide +kernel

/-- prime239v2's `G` is on the curve. -/
public theorem prime239v2_generator_onCurve : onCurve prime239v2 prime239v2.G = true := by
  decide +kernel

/-- prime239v3's `G` is on the curve. -/
public theorem prime239v3_generator_onCurve : onCurve prime239v3 prime239v3.G = true := by
  decide +kernel

/-- brainpoolP224r1's `G` is on the curve. -/
public theorem brainpoolP224r1_generator_onCurve :
    onCurve brainpoolP224r1 brainpoolP224r1.G = true := by
  decide +kernel

/-- brainpoolP224t1's `G` is on the curve. -/
public theorem brainpoolP224t1_generator_onCurve :
    onCurve brainpoolP224t1 brainpoolP224t1.G = true := by
  decide +kernel

/-- brainpoolP256r1's `G` is on the curve. -/
public theorem brainpoolP256r1_generator_onCurve :
    onCurve brainpoolP256r1 brainpoolP256r1.G = true := by
  decide +kernel

/-- brainpoolP256t1's `G` is on the curve. -/
public theorem brainpoolP256t1_generator_onCurve :
    onCurve brainpoolP256t1 brainpoolP256t1.G = true := by
  decide +kernel

/-- brainpoolP320r1's `G` is on the curve. -/
public theorem brainpoolP320r1_generator_onCurve :
    onCurve brainpoolP320r1 brainpoolP320r1.G = true := by
  decide +kernel

/-- brainpoolP320t1's `G` is on the curve. -/
public theorem brainpoolP320t1_generator_onCurve :
    onCurve brainpoolP320t1 brainpoolP320t1.G = true := by
  decide +kernel

/-- brainpoolP384r1's `G` is on the curve. -/
public theorem brainpoolP384r1_generator_onCurve :
    onCurve brainpoolP384r1 brainpoolP384r1.G = true := by
  decide +kernel

/-- brainpoolP384t1's `G` is on the curve. -/
public theorem brainpoolP384t1_generator_onCurve :
    onCurve brainpoolP384t1 brainpoolP384t1.G = true := by
  decide +kernel

/-- brainpoolP512r1's `G` is on the curve. -/
public theorem brainpoolP512r1_generator_onCurve :
    onCurve brainpoolP512r1 brainpoolP512r1.G = true := by
  decide +kernel

/-- brainpoolP512t1's `G` is on the curve. -/
public theorem brainpoolP512t1_generator_onCurve :
    onCurve brainpoolP512t1 brainpoolP512t1.G = true := by
  decide +kernel

/-- `nG = O` on P-256. -/
public theorem p256_order_smul_generator : p256.n • p256.G = 0 := by
  rw [smul_eq_doubleAndAdd (.inr p256_generator_onCurve)]
  decide +kernel

/-- `nG = O` on P-384. -/
public theorem p384_order_smul_generator : p384.n • p384.G = 0 := by
  rw [smul_eq_doubleAndAdd (.inr p384_generator_onCurve)]
  decide +kernel

-- WTLS curves 8 and 9, which only WAP-261-WTLS names: `nG = O`.
example : wtls8.n • wtls8.G = 0 := by
  rw [smul_eq_doubleAndAdd (.inr (by decide +kernel))]
  decide +kernel

example : wtls9.n • wtls9.G = 0 := by
  rw [smul_eq_doubleAndAdd (.inr (by decide +kernel))]
  decide +kernel

end Spec.Ecdsa

/-! ## What `sign` signs, `verify` accepts, on P-256 and P-384, also in DER -/

namespace Spec.Ecdsa

open Spec.PrimeField (PrimeModulus)
open Spec.EcGroup
open Spec.ZMod (toGF toGF_inj toGF_add toGF_mul toGF_pow inv_mul_cancel)

/-! ## Integers in `ZMod p` -/

section NatCast

variable {p : Nat} [NeZero p]

public theorem natCast_val (x : ZMod p) : ((x.val : Nat) : ZMod p) = x :=
  Fin.ext (Nat.mod_eq_of_lt (Fin.isLt (n := p) x))

theorem natCast_eq_natCast_iff {a b : Nat} : (a : ZMod p) = (b : ZMod p) ↔ a % p = b % p :=
  ⟨fun h => congrArg (Fin.val (n := p)) h, fun h => Fin.ext h⟩

theorem natCast_zero : ((0 : Nat) : ZMod p) = 0 := Lean.Grind.Semiring.natCast_zero

/-- An integer in `[1, p − 1]` is not `0` modulo `p`. -/
theorem natCast_ne_zero {a : Nat} (h0 : 0 < a) (h : a < p) : (a : ZMod p) ≠ 0 := by
  rw [← natCast_zero, Ne, natCast_eq_natCast_iff, Nat.zero_mod, Nat.mod_eq_of_lt h]; omega

end NatCast

/-! ## The order of a point -/

section Order

variable {K : Type} [Lean.Grind.Field K] [WeierstrassCurve K] [DecidableEq K]

/-- If `[n]P = O` with `n` prime and `P ≠ O`, then `[k]P = O` only when `n ∣ k`. -/
public theorem smul_ne_zero_of_prime_order {n k : Nat} [hpm : PrimeModulus n] {P : Weierstrass.Point K}
    (hP : Weierstrass.OnCurve P) (hP0 : P ≠ .zero) (hnP : Weierstrass.smul n P = .zero)
    (hk : k % n ≠ 0) : Weierstrass.smul k P ≠ .zero := by
  intro h
  have : NeZero n := ⟨by have := hpm.prime.two_le; omega⟩
  have hk' : (k : ZMod n) ≠ 0 := by
    rw [← natCast_zero, Ne, natCast_eq_natCast_iff, Nat.zero_mod]; exact hk
  have hmod : ((k : ZMod n)⁻¹.val * k) % n = 1 % n := by
    rw [← natCast_eq_natCast_iff, Lean.Grind.Semiring.natCast_mul, natCast_val,
      inv_mul_cancel hk', Lean.Grind.Semiring.natCast_one]
  have := Weierstrass.smul_congr_mod hP hnP hmod
  rw [Weierstrass.smul_mul _ _ hP, h, Weierstrass.smul_zero, Weierstrass.smul_one] at this
  exact hP0 this.symm

end Order

/-! ## `k • P` is `[k]P` -/

section Curve

variable {c : Curve} [GoodCurve c]

omit [GoodCurve c] in
public theorem toW_inj {P Q : Point c} (h : toW P = toW Q) : P = Q := by
  cases P <;> cases Q <;> simp_all [toW, toGF_inj]

/-- An affine point on the curve over `GF p` passes `onCurve`. -/
public theorem onCurve_of_toW {P : Point c} (hc : Weierstrass.OnCurve (toW P)) (h0 : P ≠ 0) :
    onCurve c P = true := by
  cases P with
  | zero => exact absurd rfl h0
  | some x y =>
    simp only [onCurve, decide_eq_true_eq]
    apply toGF_inj.1
    change toGF y * toGF y = toGF x * toGF x * toGF x + toGF c.a * toGF x + toGF c.b at hc
    simp only [toGF_add, toGF_mul, toGF_pow]
    grind

/-- `k • P` is `[k]P`. -/
public theorem toW_smul (k : Nat) (P : Point c) : toW (k • P) = Weierstrass.smul k (toW P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show toW (Point.smul k P + P) = _
    rw [toW_add]
    exact congrArg (Weierstrass.add · (toW P)) ih

end Curve

/-! ## FIPS 186-5 §6.4.2 accepts what §6.4.1 produces -/

/-- What `sign` signs, `verify` accepts under the public key `dG`. -/
private theorem verify_of_sign (c : Curve) [GoodCurve c] (hG : onCurve c c.G = true)
    (hnG : c.n • c.G = 0) {d k : ZMod c.n} (hd : d.val ≠ 0) {r s : Nat} {Hash : HashFunction}
    {H : Hash.Digest} (h : sign c d H k = some (r, s)) :
    verify c (publicFromPrivate c d) r s H = true := by
  have hn2 := (c.n_prime).prime.two_le
  have hGc := onCurve_toW hG
  have hnG' : Weierstrass.smul c.n (toW c.G) = .zero := by
    rw [← toW_smul, hnG]; rfl
  have hval : ∀ x : ZMod c.n, x ≠ 0 → inRange c x.val = true := fun x hx => by
    have : x.val < c.n := Fin.isLt (n := c.n) x
    have : x.val ≠ 0 := fun h => hx (by rw [← natCast_val x, h]; rfl)
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]; omega
  unfold sign at h
  split at h
  · cases h
  rename_i xR hR
  dsimp only at h
  split at h
  · cases h
  rename_i hrs0
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [smul_zmod, show (0 : ZMod c.n).val = 0 from Nat.zero_mod _] at hR
    cases hR
  unfold verify verifyWith standardX publicFromPrivate
  generalize (bits2int (Spec.Modarith.bits c.n) H.toList : ZMod c.n) = e at hrs0 ⊢
  generalize hr' : (xR.val : ZMod c.n) = r' at hrs0 ⊢
  generalize hs' : k⁻¹ * (e + r' * d) = s' at hrs0 ⊢
  simp only [not_or] at hrs0
  have hd0 : d.val % c.n ≠ 0 := by
    rwa [Nat.mod_eq_of_lt (show d.val < c.n from Fin.isLt (n := c.n) d)]
  have hQ0 : d.val • c.G ≠ 0 := by
    intro h0
    apply smul_ne_zero_of_prime_order hGc (by simp [toW, Curve.G]) hnG' hd0
    rw [← toW_smul, h0]; rfl
  have hQon : onCurve c (d • c.G) = true :=
    onCurve_of_toW (by rw [smul_zmod, toW_smul]; exact Weierstrass.onCurve_smul _ hGc) hQ0
  rw [hQon, hval _ hrs0.1, hval _ hrs0.2]
  simp only [Bool.and_self, natCast_val]
  have hmod : ((e * s'⁻¹).val + (r' * s'⁻¹).val * d.val) % c.n = k.val % c.n := by
    rw [← natCast_eq_natCast_iff]
    simp only [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_mul, natCast_val]
    have hk := inv_mul_cancel hk0
    have hs := inv_mul_cancel hrs0.2
    rw [← hs'] at hs ⊢
    grind
  have heq : (e * s'⁻¹) • c.G + (r' * s'⁻¹) • d • c.G = k • c.G := by
    apply toW_inj
    simp only [smul_zmod, toW_add, toW_smul]
    rw [← Weierstrass.smul_mul _ _ hGc, ← Weierstrass.smul_add _ _ hGc,
      Weierstrass.smul_congr_mod hGc hnG' hmod]
  rw [heq, hR]
  change ((xR.val : ZMod c.n) == r') = true
  simp [hr']

/-- What `signDer` signs, `verifyDer` accepts under the public key `dG`. -/
theorem verifyDer_of_signDer (c : Curve) [GoodCurve c] (hG : onCurve c c.G = true)
    (hnG : c.n • c.G = 0) {H : HashFunction} {d : ZMod c.n} (hd : d.val ≠ 0)
    {m sig : List UInt8} (h : signDer H c d m = some sig) : verifyDer H c (publicFromPrivate c d) sig m = true := by
  simp only [signDer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, -, ⟨r, s⟩, hrs, henc⟩ := h
  unfold verifyDer verifyDerWith
  rw [(decodeSigValue_eq_some_iff sig r s).2 henc]
  exact verify_of_sign c hG hnG hd hrs

/-- A key whose public key is on the curve is not `0`. -/
theorem val_ne_zero_of_onCurve {c : Curve} {d : ZMod c.n}
    (h : onCurve c (publicFromPrivate c d) = true) : d.val ≠ 0 := by
  intro h0
  rw [publicFromPrivate, smul_zmod, h0] at h
  cases h

/-! ## P-256 and P-384 -/

/-- P-256: what `sign` signs, `verify` accepts. -/
private theorem p256_verify_of_sign {d k : ZMod p256.n} (hd : d.val ≠ 0) {r s : Nat}
    {Hash : HashFunction} {H : Hash.Digest} (h : sign p256 d H k = some (r, s)) :
    verify p256 (publicFromPrivate p256 d) r s H = true :=
  verify_of_sign p256 p256_generator_onCurve p256_order_smul_generator hd h

/-- P-384: what `sign` signs, `verify` accepts. -/
private theorem p384_verify_of_sign {d k : ZMod p384.n} (hd : d.val ≠ 0) {r s : Nat}
    {Hash : HashFunction} {H : Hash.Digest} (h : sign p384 d H k = some (r, s)) :
    verify p384 (publicFromPrivate p384 d) r s H = true :=
  verify_of_sign p384 p384_generator_onCurve p384_order_smul_generator hd h

/-- P-256: what `signDer` signs, `verifyDer` accepts, for every nonzero key. -/
public theorem p256_verifyDer_of_signDer {H : HashFunction} {d : ZMod p256.n} (hd : d.val ≠ 0)
    {m sig : List UInt8} (h : signDer H p256 d m = some sig) :
    verifyDer H p256 (publicFromPrivate p256 d) sig m = true :=
  verifyDer_of_signDer p256 p256_generator_onCurve p256_order_smul_generator hd h

/-- P-384: what `signDer` signs, `verifyDer` accepts, for every nonzero key. -/
public theorem p384_verifyDer_of_signDer {H : HashFunction} {d : ZMod p384.n} (hd : d.val ≠ 0)
    {m sig : List UInt8} (h : signDer H p384 d m = some sig) :
    verifyDer H p384 (publicFromPrivate p384 d) sig m = true :=
  verifyDer_of_signDer p384 p384_generator_onCurve p384_order_smul_generator hd h

end Spec.Ecdsa
