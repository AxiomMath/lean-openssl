module

public import MlKemAuxiliary

/-!
# ML-KEM

Sources: [FIPS 203](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf):
- `ParameterSet`, `ML_KEM_768`:
  [§8](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=48), Table 2
- `ekLength`, `dkLength`, `ciphertextLength`: the outputs of
  [Alg. 14](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=39) and
  [Alg. 16](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=41)
- `SampleMatrix`: [§5.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=37), Alg. 13,
  steps 3–7, which are [Alg. 14](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=39),
  steps 4–8
- `KPKE.KeyGen`, `KPKE.Encrypt`:
  [§5.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=37) and
  [§5.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=38), Algs. 13 and 14
- `KPKE.decryptionValue`, `KPKE.Decrypt`:
  [§5.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=40), Alg. 15, steps 1–6 and
  step 7. Running ByteEncode `k` times is `flattenBlocks` of the `k` encodings.
- `KeyGen_internal`, `Decaps_internal`:
  [§6](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=41), Algs. 16 and 18.
  [Alg. 19](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=44), `ML-KEM.KeyGen`,
  with its random `d` and `z` as arguments, is `KeyGen_internal`.
- `checkDecapsulationInput`:
  [§7.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=46), the input checks
- `Decaps`: [§7.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=46), Alg. 21
-/

namespace Spec.Fips203

open Spec.Notation

/-- `du` and `dv` are below 12, as `Compress` asks. -/
public structure ParameterSet where
  k : Nat
  η₁ : Nat
  η₂ : Nat
  du : Fin 12
  dv : Fin 12

public def ML_KEM_768 : ParameterSet := ⟨3, 2, 2, 10, 4⟩

public abbrev ekLength (P : ParameterSet) : Nat := 384 * P.k + 32

public abbrev dkLength (P : ParameterSet) : Nat := 768 * P.k + 96

/-- `32(du k + dv)`. -/
public abbrev ciphertextLength (P : ParameterSet) : Nat := 32 * P.du.val * P.k + 32 * P.dv.val

/-- `Â[i, j] ← SampleNTT(ρ‖j‖i)`, or `none` if one of the calls is `none`. -/
public def SampleMatrix (k : Nat) (ρ : Vector UInt8 32) : Option (Vector (Vector Tq k) k) :=
  Vector.ofFnM fun i => Vector.ofFnM fun j =>
    SampleNTT (ρ ‖ #v[UInt8.ofNat j.val] ‖ #v[UInt8.ofNat i.val])

namespace KPKE

/-- `(ek_PKE, dk_PKE)`, with the counter `N` as `i` for `s[i]` and `k + i` for `e[i]`. -/
public def KeyGen (P : ParameterSet) (d : Vector UInt8 32) :
    Option (Vector UInt8 (384 * P.k + 32) × Vector UInt8 (384 * P.k)) := do
  let (ρ, σ) := G (d ‖ #v[UInt8.ofNat P.k])
  let Â ← SampleMatrix P.k ρ
  let s : Vector Rq P.k := Vector.ofFn fun i => SamplePolyCBD P.η₁ (PRF P.η₁ σ (UInt8.ofNat i.val))
  let e : Vector Rq P.k :=
    Vector.ofFn fun i => SamplePolyCBD P.η₁ (PRF P.η₁ σ (UInt8.ofNat (P.k + i.val)))
  let ŝ := s.map NTT
  let ê := e.map NTT
  let tHat := matrixVectorProduct Â ŝ + ê
  return (flattenBlocks (tHat.map ByteEncode₁₂) ‖ ρ, flattenBlocks (ŝ.map ByteEncode₁₂))

/-- The counter `N` is `i` for `y[i]`, `k + i` for `e₁[i]` and `2k` for `e₂`. -/
public def Encrypt (P : ParameterSet) (ek : Vector UInt8 (384 * P.k + 32))
    (m r : Vector UInt8 32) : Option (Vector UInt8 (ciphertextLength P)) := do
  let tHat : Vector Tq P.k := (blocks (subarray ek 0 (384 * P.k) (by omega))).map ByteDecode₁₂
  let ρ := subarray ek (384 * P.k) 32 (by omega)
  let Â ← SampleMatrix P.k ρ
  let y : Vector Rq P.k := Vector.ofFn fun i => SamplePolyCBD P.η₁ (PRF P.η₁ r (UInt8.ofNat i.val))
  let e₁ : Vector Rq P.k :=
    Vector.ofFn fun i => SamplePolyCBD P.η₂ (PRF P.η₂ r (UInt8.ofNat (P.k + i.val)))
  let e₂ := SamplePolyCBD P.η₂ (PRF P.η₂ r (UInt8.ofNat (2 * P.k)))
  let ŷ := y.map NTT
  let u := (transposeVectorProduct Â ŷ).map NTTInv + e₁
  let μ := (ByteDecode 1 m).map (Decompress 1)
  let v := NTTInv (dotProduct tHat ŷ) + e₂ + μ
  let c₁ := flattenBlocks (u.map fun f => ByteEncode P.du (f.map (Compress P.du)))
  let c₂ := ByteEncode P.dv (v.map (Compress P.dv))
  return c₁ ‖ c₂

/-- `w`. -/
public def decryptionValue (P : ParameterSet) (dk : Vector UInt8 (384 * P.k))
    (c : Vector UInt8 (ciphertextLength P)) : Rq :=
  let c₁ := subarray c 0 (32 * P.du.val * P.k) (by unfold ciphertextLength; omega)
  let c₂ := subarray c (32 * P.du.val * P.k) (32 * P.dv.val) (by unfold ciphertextLength; omega)
  let u' := (blocks c₁).map fun b => (ByteDecode P.du b).map (Decompress P.du)
  let v' := (ByteDecode P.dv c₂).map (Decompress P.dv)
  let ŝ : Vector Tq P.k := (blocks dk).map ByteDecode₁₂
  v' - NTTInv (dotProduct ŝ (u'.map NTT))

public def Decrypt (P : ParameterSet) (dk : Vector UInt8 (384 * P.k))
    (c : Vector UInt8 (ciphertextLength P)) : Vector UInt8 32 :=
  ByteEncode 1 ((decryptionValue P dk c).map (Compress 1))

end KPKE

/-- `(ek, dk)`, with `dk = dk_PKE ‖ ek ‖ H(ek) ‖ z`. -/
public def KeyGen_internal (P : ParameterSet) (d z : Vector UInt8 32) :
    Option (Vector UInt8 (ekLength P) × Vector UInt8 (dkLength P)) := do
  let (ekPKE, dkPKE) ← KPKE.KeyGen P d
  return (ekPKE, (dkPKE ‖ ekPKE ‖ H ekPKE ‖ z).cast (by unfold dkLength; omega))

/-- `K'`, or `K̄` if the ciphertexts do not match. -/
def Decaps_internal (P : ParameterSet) (dk : Vector UInt8 (dkLength P))
    (c : Vector UInt8 (ciphertextLength P)) : Option (Vector UInt8 32) := do
  let dkPKE := subarray dk 0 (384 * P.k) (by unfold dkLength; omega)
  let ekPKE := subarray dk (384 * P.k) (384 * P.k + 32) (by unfold dkLength; omega)
  let h := subarray dk (768 * P.k + 32) 32 (by unfold dkLength; omega)
  let z := subarray dk (768 * P.k + 64) 32 (by unfold dkLength; omega)
  let m' := KPKE.Decrypt P dkPKE c
  let (K', r') := G (m' ‖ h)
  let Kbar := J (z ‖ c)
  let c' ← KPKE.Encrypt P ekPKE m' r'
  return if c ≠ c' then Kbar else K'

/-- The ciphertext type check, the decapsulation key type check (the lengths) and the hash
check: `(dk, c)`, or `none`. -/
public def checkDecapsulationInput (P : ParameterSet) (dk c : List UInt8) :
    Option (Vector UInt8 (dkLength P) × Vector UInt8 (ciphertextLength P)) :=
  if hc : c.length = ciphertextLength P then
    if hd : dk.length = dkLength P then
      let dk' : Vector UInt8 (dkLength P) := ⟨dk.toArray, by simp [hd]⟩
      if H (subarray dk' (384 * P.k) (384 * P.k + 32) (by unfold dkLength; omega))
          = subarray dk' (768 * P.k + 32) 32 (by unfold dkLength; omega) then
        some (dk', ⟨c.toArray, by simp [hc]⟩)
      else none
    else none
  else none

public def Decaps (P : ParameterSet) (dk c : List UInt8) : Option (Vector UInt8 32) := do
  let (dk, c) ← checkDecapsulationInput P dk c
  Decaps_internal P dk c

end Spec.Fips203
