module

import CeilDiv
import Endian
import HashFunction
import Notation
import RsaVerify
import Sha2
import Sha3
-- Its `@[csimp]` lemmas make compiled code run SHAKE256 on 64-bit lanes; a `@[csimp]` lemma acts
-- only on code compiled after it, and it is `public` because the editor also loads the private
-- imports of the modules that a file imports.
public import Sha3Theorems

/-!
# SLH-DSA signature verification

Sources: [FIPS 205](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf), verification
only (no key generation, no signing, so no `PRF` and no `PRF_msg`). The links are to its pages.
- `ParameterSet`, `SLH_DSA_SHA2_128s` … `SLH_DSA_SHAKE_256f`:
  [§11, Table 2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53) (`n`, `h`,
  `d`, `a`, `k`; `lg_w = 4` for all of them)
- `w`, `len₁`, `len₂`, `len`:
  [§5, Eqs. 5.1–5.4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=27)
- `h'`: [§7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=36)
  (`h = d ⋅ h'`)
- `m`: [§9](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=43)
- `toInt`, `toByte`:
  [§4.4, Algs. 2 and 3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=25)
- `base_2b`: [§4.4, Alg. 4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=26),
  as the text before it describes it: the `out_len` integers of the first `out_len ⋅ b` bits
  of `X`, most significant bit first
- `Address`: `ADRS` and its member functions,
  [§4.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=21) and
  [§4.3, Table 1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=24); the
  address types: [§4.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=21), footnote 5
- `ADRSc`: [§11.2, Figure 18](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=55)
- `Hmsg`, `F`, `T`, `H`: `T` is `Tℓ` in
  [§11.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=54) for SHAKE;
  [§11.2.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=55) for SHA2 with
  `n = 16`, [§11.2.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=56) for
  SHA2 with `n = 24` or `32`. `MGF1-SHA-256` and `MGF1-SHA-512` are `mgf1` of RFC 8017 (in
  spec/signature/rsaverify), `SHA-256` and `SHA-512` are FIPS 180-4's (spec/hash/sha2), `SHAKE256`
  is FIPS 202's (spec/hash/sha3), `Truncₙ` is `take n`.
- `chain`: [§5, Alg. 5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=28)
- `wots_pkFromSig`:
  [§5.3, Alg. 8](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=31)
- `xmss_pkFromSig`:
  [§6.3, Alg. 11](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=35)
- `rootFromAuthPath`: lines 8–18 of [Alg. 11](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=35),
  which are also lines 8–18 of
  [Alg. 17](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=42)
- `ht_verify`: [§7.2, Alg. 13](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=38)
- `fors_pkFromSig`:
  [§8.4, Alg. 17](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=41)
- `slh_verify_internal`:
  [§9.3, Alg. 20](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=46)
- `slh_verify`:
  [§10.3, Alg. 24](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=51) (pure
  SLH-DSA, not HashSLH-DSA)

X.509: [RFC 9909](https://www.rfc-editor.org/rfc/rfc9909):
- `verify`: [Alg. 24](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=51) with
  the public key `PK.seed ‖ PK.root` of
  [§5](https://www.rfc-editor.org/rfc/rfc9909#section-5) and the raw signature
  `R ‖ SIG_FORS ‖ SIG_HT` of [§4](https://www.rfc-editor.org/rfc/rfc9909#section-4). X.509 uses
  the empty context ([§1](https://www.rfc-editor.org/rfc/rfc9909#section-1)).

The algorithms pass addresses by value, as §4.2 allows.
-/

namespace Spec.SlhDsa

open Spec.Notation Spec.Endian Spec.RsaVerify

/-! ## Parameter sets -/

/-- The hash functions of §11.1 (SHAKE) or §11.2 (SHA2). -/
public inductive Family where
  | sha2
  | shake
  deriving @[expose] DecidableEq, Repr

/-- A row of Table 2. -/
public structure ParameterSet where
  family : Family
  n : Nat
  h : Nat
  d : Nat
  a : Nat
  k : Nat
  deriving @[expose] DecidableEq, Repr

public def SLH_DSA_SHA2_128s : ParameterSet := ⟨.sha2, 16, 63, 7, 12, 14⟩
public def SLH_DSA_SHAKE_128s : ParameterSet := ⟨.shake, 16, 63, 7, 12, 14⟩
public def SLH_DSA_SHA2_128f : ParameterSet := ⟨.sha2, 16, 66, 22, 6, 33⟩
public def SLH_DSA_SHAKE_128f : ParameterSet := ⟨.shake, 16, 66, 22, 6, 33⟩
public def SLH_DSA_SHA2_192s : ParameterSet := ⟨.sha2, 24, 63, 7, 14, 17⟩
public def SLH_DSA_SHAKE_192s : ParameterSet := ⟨.shake, 24, 63, 7, 14, 17⟩
public def SLH_DSA_SHA2_192f : ParameterSet := ⟨.sha2, 24, 66, 22, 8, 33⟩
public def SLH_DSA_SHAKE_192f : ParameterSet := ⟨.shake, 24, 66, 22, 8, 33⟩
public def SLH_DSA_SHA2_256s : ParameterSet := ⟨.sha2, 32, 64, 8, 14, 22⟩
public def SLH_DSA_SHAKE_256s : ParameterSet := ⟨.shake, 32, 64, 8, 14, 22⟩
public def SLH_DSA_SHA2_256f : ParameterSet := ⟨.sha2, 32, 68, 17, 9, 35⟩
public def SLH_DSA_SHAKE_256f : ParameterSet := ⟨.shake, 32, 68, 17, 9, 35⟩

def lg_w : Nat := 4

def w : Nat := 2 ^ lg_w

def len₁ (P : ParameterSet) : Nat := ⌈(8 * P.n) / lg_w⌉

/-- `⌊log₂(len₁ ⋅ (w − 1))⌋` is `Nat.log2`. -/
def len₂ (P : ParameterSet) : Nat := (len₁ P * (w - 1)).log2 / lg_w + 1

public def len (P : ParameterSet) : Nat := len₁ P + len₂ P

def h' (P : ParameterSet) : Nat := P.h / P.d

def m (P : ParameterSet) : Nat := ⌈(P.h - h' P) / 8⌉ + ⌈(P.k * P.a) / 8⌉ + ⌈h' P / 8⌉

/-! ## Byte strings and integers -/

def toInt (X : List UInt8) : Nat := beValue X

/-- The loop of Alg. 3 keeps the `n` lowest bytes of `x`. -/
def toByte (x n : Nat) : List UInt8 :=
  beFixedBytes n ⟨x % UInt8.size ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def base_2b (X : List UInt8) (b out_len : Nat) : List Nat :=
  (List.range out_len).map fun out => toInt X / 2 ^ (8 * X.length - (out + 1) * b) % 2 ^ b

/-! ## Addresses -/

/-- A 32-byte address `ADRS`. -/
structure Address where
  layer : UInt32 := 0
  tree : BitVec 96 := 0
  addressType : UInt32 := 0
  keyPair : UInt32 := 0
  chainOrHeight : UInt32 := 0
  hashOrIndex : UInt32 := 0

def WOTS_HASH : Nat := 0
def WOTS_PK : Nat := 1
def TREE : Nat := 2
def FORS_TREE : Nat := 3
def FORS_ROOTS : Nat := 4

def Address.setLayerAddress (a : Address) (l : Nat) : Address := { a with layer := l.toUInt32 }

def Address.setTreeAddress (a : Address) (t : Nat) : Address := { a with tree := BitVec.ofNat 96 t }

def Address.setTypeAndClear (a : Address) (Y : Nat) : Address :=
  { layer := a.layer, tree := a.tree, addressType := Y.toUInt32 }

def Address.setKeyPairAddress (a : Address) (i : Nat) : Address := { a with keyPair := i.toUInt32 }

def Address.setChainAddress (a : Address) (i : Nat) : Address :=
  { a with chainOrHeight := i.toUInt32 }

abbrev Address.setTreeHeight := Address.setChainAddress

def Address.setHashAddress (a : Address) (i : Nat) : Address := { a with hashOrIndex := i.toUInt32 }

abbrev Address.setTreeIndex := Address.setHashAddress

def Address.getKeyPairAddress (a : Address) : Nat := a.keyPair.toNat

def Address.getTreeIndex (a : Address) : Nat := a.hashOrIndex.toNat

def Address.typeSpecificBytes (a : Address) : List UInt8 :=
  toByte a.keyPair.toNat 4 ‖ toByte a.chainOrHeight.toNat 4 ‖ toByte a.hashOrIndex.toNat 4

/-- The full 32-byte address used by SHAKE. -/
def Address.bytes (a : Address) : List UInt8 :=
  toByte a.layer.toNat 4 ‖ toByte a.tree.toNat 12 ‖ toByte a.addressType.toNat 4 ‖ a.typeSpecificBytes

/-- The compressed 22-byte address used by SHA-2 (Figure 18). -/
def ADRSc (a : Address) : List UInt8 :=
  toByte a.layer.toNat 1 ‖ toByte a.tree.toNat 8 ‖ toByte a.addressType.toNat 1 ‖ a.typeSpecificBytes

/-! ## Hash functions -/

def SHA_256 (M : List UInt8) : List UInt8 := (Spec.Sha2.sha256 M).toList

def SHA_512 (M : List UInt8) : List UInt8 := (Spec.Sha2.sha512 M).toList

def Hmsg (P : ParameterSet) (R PK_seed PK_root M : List UInt8) : List UInt8 :=
  match P.family with
  | .shake => Spec.Sha3.SHAKE256 (R ‖ PK_seed ‖ PK_root ‖ M) (8 * m P)
  | .sha2 =>
    -- `m < 2³² ⋅ hLen`, so MGF1 does not fail with "mask too long".
    if P.n = 16 then
      (mgf1 (Sha2.hashFunction .sha256)
        (R ‖ PK_seed ‖ SHA_256 (R ‖ PK_seed ‖ PK_root ‖ M)) (m P)).getD []
    else
      (mgf1 (Sha2.hashFunction .sha512)
        (R ‖ PK_seed ‖ SHA_512 (R ‖ PK_seed ‖ PK_root ‖ M)) (m P)).getD []

def F (P : ParameterSet) (PK_seed : List UInt8) (ADRS : Address) (M₁ : List UInt8) : List UInt8 :=
  match P.family with
  | .shake => Spec.Sha3.SHAKE256 (PK_seed ‖ ADRS.bytes ‖ M₁) (8 * P.n)
  | .sha2 => (SHA_256 (PK_seed ‖ toByte 0 (64 - P.n) ‖ ADRSc ADRS ‖ M₁)).take P.n

/-- `Tℓ`, for every `ℓ`. -/
def T (P : ParameterSet) (PK_seed : List UInt8) (ADRS : Address) (Mℓ : List UInt8) : List UInt8 :=
  match P.family with
  | .shake => Spec.Sha3.SHAKE256 (PK_seed ‖ ADRS.bytes ‖ Mℓ) (8 * P.n)
  | .sha2 =>
    if P.n = 16 then (SHA_256 (PK_seed ‖ toByte 0 (64 - P.n) ‖ ADRSc ADRS ‖ Mℓ)).take P.n
    else (SHA_512 (PK_seed ‖ toByte 0 (128 - P.n) ‖ ADRSc ADRS ‖ Mℓ)).take P.n

/-- §11 gives `H` the formula of `Tℓ` in each case. -/
abbrev H := T

/-! ## WOTS+, XMSS, the hypertree and FORS -/

def chain (P : ParameterSet) (X : List UInt8) (i s : Nat) (PK_seed : List UInt8) (ADRS : Address) :
    List UInt8 :=
  (List.range' i s).foldl (fun tmp j => F P PK_seed (ADRS.setHashAddress j) tmp) X

def wots_pkFromSig (P : ParameterSet) (sig M PK_seed : List UInt8) (ADRS : Address) : List UInt8 :=
  let msg := base_2b M lg_w (len₁ P)
  let csum := (msg.map fun mᵢ => w - 1 - mᵢ).sum
  let csum := csum <<< ((8 - len₂ P * lg_w % 8) % 8)
  let msg := msg ‖ base_2b (toByte csum ⌈(len₂ P * lg_w) / 8⌉) lg_w (len₂ P)
  let tmp := (List.range (len P)).flatMap fun i =>
    chain P (sig.extract (i * P.n) ((i + 1) * P.n)) (msg.getD i 0) (w - 1 - msg.getD i 0) PK_seed
      (ADRS.setChainAddress i)
  let wotspkADRS := (ADRS.setTypeAndClear WOTS_PK).setKeyPairAddress ADRS.getKeyPairAddress
  T P PK_seed wotspkADRS tmp

/-- The root of a tree of height `height` from `node`, the node at height 0 and index `idx`,
and its authentication path `AUTH`. -/
def rootFromAuthPath (P : ParameterSet) (idx height : Nat) (node AUTH PK_seed : List UInt8)
    (ADRS : Address) : List UInt8 :=
  ((List.range height).foldl (fun (node, ADRS) k =>
    let ADRS := ADRS.setTreeHeight (k + 1)
    let AUTHₖ := AUTH.extract (k * P.n) ((k + 1) * P.n)
    if idx / 2 ^ k % 2 = 0 then
      let ADRS := ADRS.setTreeIndex (ADRS.getTreeIndex / 2)
      (H P PK_seed ADRS (node ‖ AUTHₖ), ADRS)
    else
      let ADRS := ADRS.setTreeIndex ((ADRS.getTreeIndex - 1) / 2)
      (H P PK_seed ADRS (AUTHₖ ‖ node), ADRS)) (node, ADRS)).1

def xmss_pkFromSig (P : ParameterSet) (idx : Nat) (SIG_XMSS M PK_seed : List UInt8)
    (ADRS : Address) : List UInt8 :=
  let ADRS := (ADRS.setTypeAndClear WOTS_HASH).setKeyPairAddress idx
  let sig := SIG_XMSS.extract 0 (len P * P.n)
  let AUTH := SIG_XMSS.extract (len P * P.n) ((len P + h' P) * P.n)
  let node := wots_pkFromSig P sig M PK_seed ADRS
  let ADRS := (ADRS.setTypeAndClear TREE).setTreeIndex idx
  rootFromAuthPath P idx (h' P) node AUTH PK_seed ADRS

def ht_verify (P : ParameterSet) (M SIG_HT PK_seed : List UInt8) (idx_tree idx_leaf : Nat)
    (PK_root : List UInt8) : Bool :=
  let XMSSSignature (j : Nat) := SIG_HT.extract (j * (h' P + len P) * P.n)
    ((j + 1) * (h' P + len P) * P.n)
  let ADRS : Address := {}
  let ADRS := ADRS.setTreeAddress idx_tree
  let node := xmss_pkFromSig P idx_leaf (XMSSSignature 0) M PK_seed ADRS
  let (node, _, _) := (List.range' 1 (P.d - 1)).foldl (fun (node, idx_tree, ADRS) j =>
    let idx_leaf := idx_tree % 2 ^ h' P
    let idx_tree := idx_tree >>> h' P
    let ADRS := (ADRS.setLayerAddress j).setTreeAddress idx_tree
    (xmss_pkFromSig P idx_leaf (XMSSSignature j) node PK_seed ADRS, idx_tree, ADRS))
    (node, idx_tree, ADRS)
  node == PK_root

def fors_pkFromSig (P : ParameterSet) (SIG_FORS md PK_seed : List UInt8) (ADRS : Address) :
    List UInt8 :=
  let indices := base_2b md P.a P.k
  let root := (List.range P.k).flatMap fun i =>
    let sk := SIG_FORS.extract (i * (P.a + 1) * P.n) ((i * (P.a + 1) + 1) * P.n)
    let ADRS := (ADRS.setTreeHeight 0).setTreeIndex (i * 2 ^ P.a + indices.getD i 0)
    let node := F P PK_seed ADRS sk
    let auth := SIG_FORS.extract ((i * (P.a + 1) + 1) * P.n) ((i + 1) * (P.a + 1) * P.n)
    rootFromAuthPath P (indices.getD i 0) P.a node auth PK_seed ADRS
  let forspkADRS := (ADRS.setTypeAndClear FORS_ROOTS).setKeyPairAddress ADRS.getKeyPairAddress
  T P PK_seed forspkADRS root

/-! ## SLH-DSA -/

/-- The public key `PK = (PK.seed, PK.root)`; Alg. 20's `h/d` is `h'`. -/
def slh_verify_internal (P : ParameterSet) (M SIG PK_seed PK_root : List UInt8) : Bool :=
  if SIG.length ≠ (1 + P.k * (1 + P.a) + P.h + P.d * len P) * P.n then false
  else
    let ADRS : Address := {}
    let R := SIG.extract 0 P.n
    let SIG_FORS := SIG.extract P.n ((1 + P.k * (1 + P.a)) * P.n)
    let SIG_HT := SIG.extract ((1 + P.k * (1 + P.a)) * P.n)
      ((1 + P.k * (1 + P.a) + P.h + P.d * len P) * P.n)
    let digest := Hmsg P R PK_seed PK_root M
    let mdBytes := ⌈(P.k * P.a) / 8⌉
    let treeBytes := ⌈(P.h - h' P) / 8⌉
    let leafBytes := ⌈h' P / 8⌉
    let md := digest.extract 0 mdBytes
    let tmp_idx_tree := digest.extract mdBytes (mdBytes + treeBytes)
    let tmp_idx_leaf := digest.extract (mdBytes + treeBytes) (mdBytes + treeBytes + leafBytes)
    let idx_tree := toInt tmp_idx_tree % 2 ^ (P.h - h' P)
    let idx_leaf := toInt tmp_idx_leaf % 2 ^ h' P
    let ADRS := ADRS.setTreeAddress idx_tree
    let ADRS := (ADRS.setTypeAndClear FORS_TREE).setKeyPairAddress idx_leaf
    let PK_FORS := fors_pkFromSig P SIG_FORS md PK_seed ADRS
    ht_verify P PK_FORS SIG_HT PK_seed idx_tree idx_leaf PK_root

def slh_verify (P : ParameterSet) (M SIG ctx PK_seed PK_root : List UInt8) : Bool :=
  if ctx.length > 255 then false
  else slh_verify_internal P (toByte 0 1 ‖ toByte ctx.length 1 ‖ ctx ‖ M) SIG PK_seed PK_root

/-! ## X.509 -/

/-- `slh_verify` with the public key `PK.seed ‖ PK.root`; a public key of another length than
`2n` is `false`. -/
public def verify (P : ParameterSet) (pk message ctx signature : List UInt8) : Bool :=
  pk.length == 2 * P.n && slh_verify P message signature ctx (pk.extract 0 P.n) (pk.extract P.n)

end Spec.SlhDsa
