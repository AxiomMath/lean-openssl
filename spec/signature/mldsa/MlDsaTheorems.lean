module

public import MlDsa
import all MlDsa
import all Asn1
import all Block
import all CeilDiv
import all Endian
import all IntegerEncoding
import all Notation
import all Padding
import all Sha3

/-!
# ML-DSA: theorems and examples for `MlDsa.lean`

Sources:
- Examples: [FIPS 204](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf) Tables 1 and 2
  and Appendix B, and cases of pure ML-DSA (test groups 1, 3 and 5) of `internalProjection.json`
  in NIST's ACVP vectors `ML-DSA-sigVer-FIPS204`:
  <https://github.com/usnistgov/ACVP-Server/tree/master/gen-val/json-files/ML-DSA-sigVer-FIPS204>

No example hashes: one Keccak-p permutation of `Sha3.lean` costs the kernel some seven seconds,
and one verification about a hundred. So the examples check the steps without a hash: the hints
of a valid and of three invalid cases, which `HintBitUnpack` rejects before any hash. The
accepting path (`ExpandA`, `SampleInBall`, the NTTs, `UseHint`, `w1Encode`, the comparison of
`c̃`) is checked by running the compiled `verify` on the valid and invalid cases 3, 9, 11, 15, 33,
38, 44, 63, 65 and 67 of these vectors, all with the expected result, outside the build.
-/

namespace Spec.Fips204

/-! ## Theorems -/

/-- `verify` accepts only the lengths of Table 2, and contexts of at most 255 bytes. -/
public theorem verify_lengths (P : ParameterSet) (pk message ctx signature : List UInt8)
    (h : verify P pk message ctx signature = true) :
    pk.length = pkLength P ∧ signature.length = sigLength P ∧ ctx.length ≤ 255 := by
  simp only [verify, Verify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpk, hsig⟩, hv⟩ := h
  refine ⟨hpk, hsig, ?_⟩
  split at hv
  · simp at hv
  · omega

/-! ## Examples -/

-- Table 2: the lengths of the public keys and the signatures.
example : (pkLength ML_DSA_44, sigLength ML_DSA_44) = (1312, 2420)
    ∧ (pkLength ML_DSA_65, sigLength ML_DSA_65) = (1952, 3309)
    ∧ (pkLength ML_DSA_87, sigLength ML_DSA_87) = (2592, 4627) := by
  decide +kernel

-- Table 1: `β = τ · η`, and `(q − 1)/(2γ₂)`, the number of values of `w₁`'s coefficients.
example : (ML_DSA_44.β, ML_DSA_65.β, ML_DSA_87.β) = (78, 196, 120)
    ∧ ((q - 1) / (2 * ML_DSA_44.γ₂), (q - 1) / (2 * ML_DSA_65.γ₂)) = (44, 16) := by
  decide +kernel

-- Appendix B: `zetas[1..255]` (Appendix B lists 0 for the unused `zetas[0]`).
example : (List.ofFn fun m : Fin 256 => zetas[m].val).tail = [4808194, 3765607, 3761513, 5178923,
    5496691, 5234739, 5178987, 7778734, 3542485, 2682288, 2129892, 3764867, 7375178, 557458,
    7159240, 5010068, 4317364, 2663378, 6705802, 4855975, 7946292, 676590, 7044481, 5152541,
    1714295, 2453983, 1460718, 7737789, 4795319, 2815639, 2283733, 3602218, 3182878, 2740543,
    4793971, 5269599, 2101410, 3704823, 1159875, 394148, 928749, 1095468, 4874037, 2071829,
    4361428, 3241972, 2156050, 3415069, 1759347, 7562881, 4805951, 3756790, 6444618, 6663429,
    4430364, 5483103, 3192354, 556856, 3870317, 2917338, 1853806, 3345963, 1858416, 3073009,
    1277625, 5744944, 3852015, 4183372, 5157610, 5258977, 8106357, 2508980, 2028118, 1937570,
    4564692, 2811291, 5396636, 7270901, 4158088, 1528066, 482649, 1148858, 5418153, 7814814,
    169688, 2462444, 5046034, 4213992, 4892034, 1987814, 5183169, 1736313, 235407, 5130263,
    3258457, 5801164, 1787943, 5989328, 6125690, 3482206, 4197502, 7080401, 6018354, 7062739,
    2461387, 3035980, 621164, 3901472, 7153756, 2925816, 3374250, 1356448, 5604662, 2683270,
    5601629, 4912752, 2312838, 7727142, 7921254, 348812, 8052569, 1011223, 6026202, 4561790,
    6458164, 6143691, 1744507, 1753, 6444997, 5720892, 6924527, 2660408, 6600190, 8321269,
    2772600, 1182243, 87208, 636927, 4415111, 4423672, 6084020, 5095502, 4663471, 8352605,
    822541, 1009365, 5926272, 6400920, 1596822, 4423473, 4620952, 6695264, 4969849, 2678278,
    4611469, 4829411, 635956, 8129971, 5925040, 4234153, 6607829, 2192938, 6653329, 2387513,
    4768667, 8111961, 5199961, 3747250, 2296099, 1239911, 4541938, 3195676, 2642980, 1254190,
    8368000, 2998219, 141835, 8291116, 2513018, 7025525, 613238, 7070156, 6161950, 7921677,
    6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452, 6757063, 2105286, 6006015,
    6346610, 586241, 7200804, 527981, 5637006, 6903432, 1994046, 2491325, 6987258, 507927,
    7192532, 7655613, 6545891, 5346675, 8041997, 2647994, 3009748, 5767564, 4148469, 749577,
    4357667, 3980599, 2569011, 6764887, 1723229, 1665318, 2028038, 1163598, 5011144, 3994671,
    8368538, 7009900, 3020393, 3363542, 214880, 545376, 7609976, 3105558, 7277073, 508145,
    7826699, 860144, 3430436, 140244, 6866265, 6195333, 3123762, 2358373, 6187330, 5365997,
    6663603, 2926054, 7987710, 8077412, 3531229, 4405932, 4606686, 1900052, 7598542, 1054478,
    7648983] := by
  decide +kernel

-- `mod±` rounds to `(−α/2, α/2]`; `BitRev₈`; Alg. 14 clears the top bit and rejects `q`.
example : (modPm 5 4, modPm 6 4, modPm 7 4, modPm (-3) 5) = (1, 2, -1, 2)
    ∧ BitRev8 1 = 128 ∧ BitRev8 3 = 192 ∧ BitRev8 255 = 255
    ∧ CoeffFromThreeBytes 0x00 0x00 0x80 = some 0
    ∧ CoeffFromThreeBytes 0x00 0xe0 0x7f = some (Fin.ofNat q (q - 1))
    ∧ CoeffFromThreeBytes 0x01 0xe0 0x7f = none := by
  decide +kernel

-- Alg. 36, steps 3–5: `q − 1` is `(0, −1)`, not `((q − 1)/(2γ₂), 0)`; so `UseHint` with a hint
-- goes down from 0 to `m − 1 = 15`.
example : Decompose ((q - 1) / 32) (Fin.ofNat q (q - 1)) = (0, -1)
    ∧ UseHint ((q - 1) / 32) true (Fin.ofNat q (q - 1)) = 15
    ∧ Decompose ((q - 1) / 32) (Fin.ofNat q 261889) = (1, -261887)
    ∧ UseHint ((q - 1) / 32) true (Fin.ofNat q 261889) = 0
    ∧ UseHint ((q - 1) / 32) false (Fin.ofNat q 261889) = 1 := by
  decide +kernel

-- ML-DSA-44, tcId 3 (valid): its hint, the last `ω + k` bytes of the signature, has
-- 18, 18, 25 and 19 ones in its four rows (steps 3–19 of Alg. 21).
example : (hintRows ML_DSA_44.k ML_DSA_44.ω
    [0x0e, 0x11, 0x20, 0x22, 0x2f, 0x4b, 0x50, 0x57, 0x5c, 0x68, 0x8b, 0x9c, 0xa1, 0xb0, 0xd0, 0xd8,
      0xee, 0xfe, 0x05, 0x08, 0x27, 0x29, 0x34, 0x3d, 0x4d, 0x53, 0x87, 0x8e, 0x92, 0x9c, 0x9e,
      0xa3, 0xae, 0xb0, 0xc2, 0xc6, 0x1a, 0x22, 0x2c, 0x40, 0x47, 0x4d, 0x5a, 0x62, 0x64, 0x77,
      0x79, 0x84, 0x8d, 0x8e, 0xaa, 0xad, 0xb1, 0xb5, 0xc7, 0xda, 0xe4, 0xe7, 0xed, 0xf3, 0xf9,
      0x24, 0x26, 0x2c, 0x32, 0x36, 0x45, 0x57, 0x58, 0x61, 0x63, 0x6a, 0x6d, 0x71, 0x7b, 0x8a,
      0x94, 0xca, 0xdb, 0xe5, 0x12, 0x24, 0x3d, 0x50] 0 0).map
      (·.map List.length) = some [18, 18, 25, 19] := by
  decide +kernel

-- ML-DSA-44, tcId 9 (modified hint): the last `ω + k` bytes of the signature, where
-- a byte after the last position is not 0 (Alg. 21, step 17).
example : HintBitUnpack ML_DSA_44.k ML_DSA_44.ω
    [0x08, 0x0b, 0x10, 0x26, 0x2e, 0x51, 0x78, 0x92, 0xa1, 0xbb, 0xbf, 0xc5, 0xc9, 0xd6, 0xe7, 0xf1,
      0x0a, 0x17, 0x2b, 0x2e, 0x6c, 0x6e, 0x90, 0xa2, 0xb3, 0xb4, 0xbf, 0xd2, 0xdd, 0xe0, 0xe9,
      0x0e, 0x16, 0x20, 0x28, 0x29, 0x34, 0x4d, 0x4e, 0x5d, 0x64, 0x74, 0x7c, 0x87, 0x90, 0x93,
      0x94, 0x9c, 0xa2, 0xaf, 0xc1, 0xea, 0xfc, 0x0c, 0x2a, 0x57, 0x78, 0x86, 0x8a, 0x94, 0xa6,
      0xcd, 0xdb, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x10, 0x1f, 0x35, 0x3e]
      = none := by
  decide +kernel

-- ML-DSA-65, tcId 38 (modified hint): the last `ω + k` bytes of the signature, where
-- the positions of a row do not increase (Alg. 21, step 9).
example : HintBitUnpack ML_DSA_65.k ML_DSA_65.ω
    [0x2e, 0x3a, 0x6d, 0x87, 0xc6, 0xcc, 0x04, 0x6e, 0x7e, 0xcb, 0xd7, 0xfa, 0x11, 0x2f, 0x3e, 0x5c,
      0x15, 0x1d, 0x23, 0x75, 0xc9, 0x26, 0x61, 0xc8, 0xfd, 0x57, 0x72, 0x7b, 0xcf, 0xd1, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x0c, 0x10, 0x15, 0x19, 0x1f]
      = none := by
  decide +kernel

-- ML-DSA-87, tcId 65 (modified hint): the last `ω + k` bytes of the signature, where
-- a byte after the last position is not 0 (Alg. 21, step 17).
example : HintBitUnpack ML_DSA_87.k ML_DSA_87.ω
    [0x60, 0x6c, 0x88, 0x95, 0xb5, 0xbc, 0xd2, 0xff, 0x63, 0x83, 0xd8, 0xdd, 0xe2, 0x22, 0x49, 0x70,
      0x76, 0x87, 0x91, 0x97, 0xba, 0xe3, 0xe5, 0xf5, 0x13, 0x57, 0x64, 0x89, 0x9e, 0xc0, 0xe5,
      0x17, 0x31, 0x8a, 0xb0, 0xee, 0x1c, 0x64, 0xa4, 0xf3, 0x16, 0x24, 0x25, 0x9d, 0xd1, 0xf3,
      0x13, 0x5f, 0x70, 0x84, 0x93, 0xc3, 0xc5, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08,
      0x0d, 0x18, 0x1f, 0x24, 0x28, 0x2e, 0x34]
      = none := by
  decide +kernel

-- The length checks: a signature one byte short, and `ctx` of 256 bytes (Alg. 3, step 2).
example : verify ML_DSA_44 (List.replicate 1312 0) [] [] (List.replicate 2419 0) = false
    ∧ Verify ML_DSA_44 [] [] [] (List.replicate 256 0) = none := by
  decide +kernel

end Spec.Fips204
