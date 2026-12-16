module

public import SlhDsa
import all SlhDsa
import all Asn1
import all Block
import all CeilDiv
import all Endian
import all HashFunction
import all IntegerEncoding
import all Notation
import all Padding
import all RsaVerify
import all Sha2
import all Sha3

/-!
# SLH-DSA: theorems and examples for `SlhDsa.lean`

Sources:
- Examples: FIPS 205, Table 2 and §5; RFC 9909 §3; and NIST's ACVP vectors
  SLH-DSA-sigVer-FIPS205 (`tcId` 266, 435 and 504), from
  <https://github.com/usnistgov/ACVP-Server/tree/master/gen-val/json-files/SLH-DSA-sigVer-FIPS205>
- A whole verification takes thousands of hash calls, which the kernel
  does not evaluate in reasonable time, so the examples check its parts on these vectors: the
  message digest `Hmsg` and the leaf `F(PK.seed, ADRS, sk)` with SHA-2, and the digest split
  and the address of the first FORS leaf with SHAKE. One SHAKE256 call takes the kernel about
  8 s, so no example computes one (spec/hash/sha3 has its examples). These intermediate values are
  not in the vector files; they were computed with Python's `hashlib` from the vectors, by a
  program that accepts all 336 pure and internal sigVer vectors.
- In a separate run, `#eval` of `verify` on whole signatures matched the ACVP result on 41
  vectors. Tests also supplied OpenSSL with certificate chains signed with SLH-DSA-SHA2-128s
  and SLH-DSA-SHAKE-128s.
-/

namespace Spec.SlhDsa

open Spec.Notation

/-! ## Theorems -/

/-- `verify` rejects wrong public key and signature lengths and contexts over 255 bytes. -/
public theorem verify_eq_false (P : ParameterSet) (pk message ctx signature : List UInt8)
    (h : pk.length ≠ 2 * P.n ∨ 255 < ctx.length ∨
      signature.length ≠ (1 + P.k * (1 + P.a) + P.h + P.d * len P) * P.n) :
    verify P pk message ctx signature = false := by
  unfold verify slh_verify slh_verify_internal
  rcases h with h | h | h <;> simp [h]

/-! ## Examples -/

/-- Alg. 4 as written, for the examples: the `while` loop as `b` passes of an `if`. -/
def base_2b_alg4 (X : List UInt8) (b out_len : Nat) : List Nat := Id.run do
  let mut «in» := 0
  let mut bits := 0
  let mut total := 0
  let mut baseb := []
  for _ in List.range out_len do
    for _ in List.range b do
      if bits < b then
        total := (total <<< 8) + (X.getD «in» 0).toNat
        «in» := «in» + 1
        bits := bits + 8
    bits := bits - b
    baseb := baseb ++ [(total >>> bits) % 2 ^ b]
  return baseb

def table2 : List ParameterSet :=
  [SLH_DSA_SHA2_128s, SLH_DSA_SHAKE_128s, SLH_DSA_SHA2_128f, SLH_DSA_SHAKE_128f,
    SLH_DSA_SHA2_192s, SLH_DSA_SHAKE_192s, SLH_DSA_SHA2_192f, SLH_DSA_SHAKE_192f,
    SLH_DSA_SHA2_256s, SLH_DSA_SHAKE_256s, SLH_DSA_SHA2_256f, SLH_DSA_SHAKE_256f]

-- Table 2's `h'`, `m`, pk bytes (`2n`) and sig bytes (the length of Alg. 20, line 1), and §5's
-- `len₂ = 3` and `len = 2n + 3`.
example :
    table2.map (fun P => (h' P, m P, 2 * P.n, (1 + P.k * (1 + P.a) + P.h + P.d * len P) * P.n))
      = [(9, 30, 32, 7856), (9, 30, 32, 7856), (3, 34, 32, 17088), (3, 34, 32, 17088),
        (9, 39, 48, 16224), (9, 39, 48, 16224), (3, 42, 48, 35664), (3, 42, 48, 35664),
        (8, 47, 64, 29792), (8, 47, 64, 29792), (4, 49, 64, 49856), (4, 49, 64, 49856)]
    ∧ table2.all (fun P => len₂ P == 3 && len P == 2 * P.n + 3) := by
  decide

-- Algs. 2–4; `base_2b` gives what Alg. 4 gives.
example : toInt [0x01, 0x02] = 258 ∧ toByte 258 4 = [0, 0, 1, 2]
    ∧ toByte 0x10203 2 = [0x02, 0x03]
    ∧ base_2b [0x12, 0x34, 0x56] 4 6 = [1, 2, 3, 4, 5, 6]
    ∧ base_2b [0x12, 0x34, 0x56] 12 2 = [0x123, 0x456]
    ∧ base_2b [0x12, 0x34, 0x56] 4 3 = [1, 2, 3]
    ∧ base_2b [0x12, 0x34, 0x56] 4 3 = base_2b_alg4 [0x12, 0x34, 0x56] 4 3
    ∧ base_2b [0x12, 0x34, 0x56] 12 2 = base_2b_alg4 [0x12, 0x34, 0x56] 12 2
    ∧ base_2b [0x12, 0x34, 0x56, 0x78] 9 3 = base_2b_alg4 [0x12, 0x34, 0x56, 0x78] 9 3 := by
  decide +kernel

/-! ### `tcId` 504: SLH-DSA-SHAKE-256s, internal interface, message `78`, signature valid -/

/-- `Hmsg(R, PK.seed, PK.root, M)` of this vector (SHAKE256; computed outside Lean, see above). -/
def digest504 : List UInt8 :=
  [0x48, 0x0a, 0xa1, 0x1f, 0x08, 0xe7, 0xca, 0x0d, 0x64, 0x0b, 0x5f, 0x62, 0x19, 0xf9, 0x6d, 0x0c,
    0x6a, 0x98, 0x58, 0xfa, 0xc0, 0xac, 0x73, 0x37, 0x6c, 0x15, 0x41, 0x4f, 0x50, 0xe5, 0x06, 0x51,
    0x41, 0x91, 0xc0, 0x95, 0x8c, 0x99, 0x9b, 0x21, 0xbf, 0x22, 0x54, 0x1a, 0x42, 0x25, 0x5f]

-- Alg. 20, lines 9–13: `md` and its first FORS index, `idx_tree` and `idx_leaf`.
example : (base_2b (digest504.extract 0 39) 14 22).head? = some 4610
    ∧ toInt (digest504.extract 39 46) % 2 ^ 56 = 9498828392251941
    ∧ toInt (digest504.extract 46 47) % 2 ^ 8 = 95 := by
  decide +kernel

/-- The address of the first FORS leaf: Alg. 20, lines 14–16, and Alg. 17, lines 4–5. -/
def leafADRS504 : Address :=
  (((Address.setTreeAddress {} 9498828392251941).setTypeAndClear FORS_TREE
    ).setKeyPairAddress 95).setTreeHeight 0 |>.setTreeIndex (0 * 2 ^ 14 + 4610)

-- Table 1 and Figure 18 (the compressed address).
example : leafADRS504.bytes = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x21, 0xbf, 0x22,
        0x54, 0x1a, 0x42, 0x25, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x5f, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x12, 0x02]
    ∧ ADRSc leafADRS504 = [0x00, 0x00, 0x21, 0xbf, 0x22, 0x54, 0x1a, 0x42, 0x25, 0x03, 0x00, 0x00,
        0x00, 0x5f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x02]
    ∧ leafADRS504.getKeyPairAddress = 95 ∧ leafADRS504.getTreeIndex = 4610 := by
  decide +kernel

/-! ### `tcId` 266: SLH-DSA-SHA2-128s; `tcId` 435: SLH-DSA-SHA2-192s -/

-- `tcId` 266, Alg. 17, line 6: the first FORS leaf, with `F` of §11.2.1 (SHA-256). Its index is
-- 1875 and the address has `idx_tree = 168167343959836` and `idx_leaf = 55`.
example : F SLH_DSA_SHA2_128s
      [0xcf, 0x53, 0x39, 0xf7, 0xb7, 0x48, 0xf3, 0xb4, 0x8c, 0x0b, 0xbf, 0x22, 0x39, 0x2e, 0x6f,
        0x42]
      ((((Address.setTreeAddress {} 168167343959836).setTypeAndClear FORS_TREE
        ).setKeyPairAddress 55).setTreeHeight 0 |>.setTreeIndex 1875)
      [0xf7, 0x84, 0xd0, 0x4c, 0xd8, 0x3c, 0x48, 0x06, 0xf2, 0x8f, 0x92, 0xfa, 0xb1, 0x52, 0x70,
        0xa3]
    = [0xeb, 0xec, 0x4b, 0x41, 0xab, 0x9c, 0x7e, 0x68, 0x0e, 0x40, 0x3a, 0xce, 0x99, 0xca, 0x89,
        0xb3] := by
  decide +kernel

-- `tcId` 435 (message `67`, signature invalid), Alg. 20, line 8: `Hmsg` of §11.2.2
-- (MGF1-SHA-512 of SHA-512).
example : Hmsg SLH_DSA_SHA2_192s
      [0x51, 0x65, 0x67, 0xbc, 0xd5, 0xb5, 0x1c, 0x0b, 0x57, 0xae, 0xbf, 0x6f, 0x99, 0xe0, 0x85,
        0x6e, 0x26, 0xdc, 0x12, 0x5c, 0xef, 0x55, 0x1d, 0x71]
      [0x71, 0xf7, 0xa7, 0xa2, 0x4e, 0x63, 0x69, 0x39, 0x81, 0xe2, 0x25, 0x7f, 0xbe, 0x5b, 0x58,
        0x8c, 0xa9, 0x94, 0xf5, 0xc8, 0xff, 0x0b, 0x38, 0x5e]
      [0x98, 0xd5, 0xd5, 0xdd, 0xff, 0xe0, 0x88, 0xf2, 0xfc, 0xf6, 0x2c, 0x17, 0xca, 0xcf, 0x79,
        0xc0, 0xe2, 0x6e, 0xa1, 0x5d, 0x77, 0x83, 0xeb, 0x31]
      [0x67]
    = [0xe2, 0x09, 0x1e, 0x04, 0x12, 0x6f, 0xf8, 0xc4, 0xc8, 0xb2, 0xc0, 0xe3, 0xe8, 0xef, 0x94,
        0x42, 0x21, 0xab, 0x9e, 0x44, 0x6b, 0xfd, 0x6a, 0xf6, 0x23, 0x7d, 0xb6, 0xc2, 0x85, 0xc4,
        0x35, 0x4d, 0xf2, 0xaa, 0x10, 0x48, 0x16, 0x02, 0x9c] := by
  decide +kernel

-- Wrong lengths: a public key of 31 bytes, a signature of 17089 bytes (as `tcId` 1) and a context
-- of 256 bytes, for SLH-DSA-SHA2-128f.
example : verify SLH_DSA_SHA2_128f (List.replicate 31 0) [] [] (List.replicate 17088 0) = false
    ∧ verify SLH_DSA_SHA2_128f (List.replicate 32 0) [] [] (List.replicate 17089 0) = false
    ∧ verify SLH_DSA_SHA2_128f (List.replicate 32 0) [] (List.replicate 256 0)
      (List.replicate 17088 0) = false := by
  decide +kernel

end Spec.SlhDsa
