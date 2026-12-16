module

public import HashFunction
public import IntegerEncoding
public import Notation
public import CeilDivTheorems
public import Block
public import Sha1
public import Sha2
public import Sha3
-- Its `@[csimp]` lemmas make compiled code run SHA-3 as a sponge on bytes, and it is `public`
-- because the editor also loads the private imports of the modules that a file imports.
public import Sha3Theorems
public import Asn1
public import Algorithms.Hashes
import all CeilDiv
import all HashFunction

/-!
# RSA signature verification

Sources: [RFC 8017](https://www.rfc-editor.org/rfc/rfc8017):
- `modulusLength`: `k` in [§2](https://www.rfc-editor.org/rfc/rfc8017#section-2)
- `publicKeyOk`: [§3.1](https://www.rfc-editor.org/rfc/rfc8017#section-3.1)
- `rsavp1`: [§5.2.2](https://www.rfc-editor.org/rfc/rfc8017#section-5.2.2)
- `mgf1`: [Appendix B.2.1](https://www.rfc-editor.org/rfc/rfc8017#appendix-B.2.1)
- `digestInfo`: the `DigestInfo`, with the hash functions of spec/algorithms, of [§9.2](https://www.rfc-editor.org/rfc/rfc8017#section-9.2)
  step 2
- `emsaPkcs1Encode`: [§9.2](https://www.rfc-editor.org/rfc/rfc8017#section-9.2)
- `pkcs1Verify`: [§8.2.2](https://www.rfc-editor.org/rfc/rfc8017#section-8.2.2)
- `clearLeftmostBits`: [§9.1.1](https://www.rfc-editor.org/rfc/rfc8017#section-9.1.1), step 11
- `emsaPssVerify`: [§9.1.2](https://www.rfc-editor.org/rfc/rfc8017#section-9.1.2)
- `pssVerify`: [§8.1.2](https://www.rfc-editor.org/rfc/rfc8017#section-8.1.2)

The hash functions take input of any length, so "message too long" does not occur. RSASSA-PSS
uses MGF1 with the hash function `mgfHash`, by default `Hash`, as §8.1 recommends.
-/

namespace Spec.RsaVerify

open Spec.Notation Spec.Modarith Spec.Block
open Spec.Asn1 (Tlv oidTlv tagNull tagOctetString)
open Spec.Algorithms (DigestAlgorithm)

/-! ## Keys and RSAVP1 -/

/-- `k`, the length in octets of the modulus `n`. -/
public def modulusLength (n : Nat) : Nat := ⌈bits n / 8⌉

/-- The public keys `(n, e)` that RSAVP1 and RSAEP accept, also with `e < 3`. -/
public def publicKeyOk (n e : Nat) : Bool :=
  -- OpenSSL deviates from RFC 8017 §3.1, whose valid keys §5 assumes: it also accepts exponents
  -- below 3 and even exponents.
  n % 2 == 1 && e < n
    -- Unspecified in RFC 8017 §3.1; OpenSSL's choice of size limits on n and e.
    && bits n ≤ 16384 && (bits n ≤ 3072 || bits e ≤ 64)

/-- `RSAVP1 ((n, e), s)`, with `none` as "signature representative out of range" or a key that
`publicKeyOk` rejects. -/
public def rsavp1 (n e s : Nat) : Option Nat :=
  if publicKeyOk n e && s < n then some (Nat.powMod s e n) else none

/-! ## MGF1 -/

/-- `MGF1 (mgfSeed, maskLen)` with the hash function `Hash`, with `none` as "mask too long". -/
public def mgf1 (Hash : HashFunction) (mgfSeed : List UInt8) (maskLen : Nat) : Option (List UInt8) :=
  -- step 1
  if 2 ^ 32 * Hash.L < maskLen then none
  else do
    -- steps 2-3
    let T ← (List.range ⌈maskLen / Hash.L⌉).mapM fun counter => do
      let C ← I2OSP(counter, 4)
      pure (Hash.hash (mgfSeed ‖ C)).toList
    -- step 4
    pure (T.flatten.take maskLen)

/-- The mask is `maskLen` octets: the length that `xorBytes` needs in EMSA-PSS and EME-OAEP. -/
public theorem length_of_mgf1 {Hash : HashFunction} {mgfSeed mask : List UInt8} {maskLen : Nat}
    (h : mgf1 Hash mgfSeed maskLen = some mask) : mask.length = maskLen := by
  have hblocks : ∀ (l : List Nat) (T : List (List UInt8)),
      l.mapM (fun counter => do
        let C ← I2OSP(counter, 4)
        pure (Hash.hash (mgfSeed ‖ C)).toList) = some T → T.flatten.length = l.length * Hash.L := by
    intro l
    induction l with
    | nil => intro T hT; simp at hT; subst hT; simp
    | cons x l ih =>
      intro T hT
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hT
      obtain ⟨b, ⟨C, -, rfl⟩, bs, hbs, rfl⟩ := hT
      simp only [List.flatten_cons, List.length_append, Vector.length_toList, ih bs hbs,
        List.length_cons, Nat.succ_mul]
      omega
  unfold mgf1 at h
  split at h
  · cases h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨T, hT, rfl⟩ := h
    rw [List.length_take, hblocks _ _ hT, List.length_range]
    exact Nat.min_eq_left (Spec.le_ceilDiv_mul maskLen Hash.L Hash.L_pos)

/-! ## RSASSA-PKCS1-v1_5 -/

/-- The DER encoding of the `DigestInfo` of the hash value `H`. -/
-- Unspecified in RFC 8017 §9.2 Note 1, which lists no SHA-3 function; OpenSSL's choice: NULL
-- parameters, as for SHA-2.
def digestInfo (a : DigestAlgorithm) (H : List UInt8) : List UInt8 :=
  let algorithm := Tlv.sequence [oidTlv a.oid, Tlv.primitive tagNull []]
  (Tlv.sequence [algorithm, Tlv.primitive tagOctetString H]).encode

/-- `EMSA-PKCS1-V1_5-ENCODE (M, emLen)`, with `none` as "intended encoded message length too
short". -/
def emsaPkcs1Encode (a : DigestAlgorithm) (M : List UInt8) (emLen : Nat) : Option (List UInt8) :=
  -- step 1
  let H := (a.hashFunction.hash M).toList
  -- step 2
  let T := digestInfo a H
  -- step 3
  if emLen < T.length + 11 then none
  else
    -- step 4
    let PS := List.replicate (emLen - T.length - 3) 0xff
    -- step 5
    some (([0x00, 0x01] : List UInt8) ‖ PS ‖ [0x00] ‖ T)

/-- `RSASSA-PKCS1-V1_5-VERIFY ((n, e), M, S)`: `some true` is "valid signature", `some false`
is "invalid signature" and `none` is "RSA modulus too short". -/
public def pkcs1Verify (a : DigestAlgorithm) (n e : Nat) (M S : List UInt8) : Option Bool :=
  let k := modulusLength n
  -- step 1
  if S.length ≠ k then some false
  else
    -- step 2
    let s := OS2IP(S)
    match rsavp1 n e s with
    | none => some false
    | some m =>
      match I2OSP(m, k) with
      | none => some false
      | some EM =>
        -- step 3
        match emsaPkcs1Encode a M k with
        | none => none
        -- step 4
        | some EM' => some (EM == EM')

/-! ## RSASSA-PSS -/

/-- Set the leftmost `n` bits of the leftmost octet to zero. -/
def clearLeftmostBits (n : Nat) : List UInt8 → List UInt8
  | [] => []
  | b :: rest => UInt8.ofNat (b.toNat % 2 ^ (8 - n)) :: rest

/-- `EMSA-PSS-VERIFY (M, EM, emBits)` at the salt length `sLen`, with MGF1 over `mgfHash`: `true`
is "consistent". -/
public def emsaPssVerify (Hash : HashFunction) (M EM : List UInt8) (emBits sLen : Nat)
    (mgfHash : HashFunction := Hash) : Bool :=
  let hLen := Hash.L
  let emLen := ⌈emBits / 8⌉
  if EM.length ≠ emLen then false else
  -- Step 2. The hash accepts every message length (step 1).
  let mHash := (Hash.hash M).toList
  -- Steps 3–4
  if emLen < hLen + sLen + 2 then false else
  if EM.getLast? != some 0xbc then false else
  -- Step 5
  let maskedDB := EM.take (emLen - hLen - 1)
  let H := (EM.drop (emLen - hLen - 1)).take hLen
  -- Step 6. Clearing bits that are already zero leaves the octet unchanged.
  let unused := 8 * emLen - emBits
  if clearLeftmostBits unused maskedDB != maskedDB then false else
  -- Step 7
  match mgf1 mgfHash H (emLen - hLen - 1) with
  | none => false
  | some dbMask =>
    -- Steps 8–9
    let DB := List.zipWith (· ^^^ ·) maskedDB dbMask
    let DB := clearLeftmostBits unused DB
    -- Step 10
    let psLen := emLen - hLen - sLen - 2
    if DB.take psLen != List.replicate psLen 0x00 || DB[psLen]? != some 0x01 then false else
    -- Steps 11–14
    let salt := DB.drop (DB.length - sLen)
    let M' := List.replicate 8 (0x00 : UInt8) ‖ mHash ‖ salt
    let H' := (Hash.hash M').toList
    H == H'

/-- `RSASSA-PSS-VERIFY ((n, e), M, S)` at the salt length `sLen`, with MGF1 over `mgfHash`: `true`
is "valid signature". -/
public def pssVerify (Hash : HashFunction) (n e : Nat) (M S : List UInt8) (sLen : Nat)
    (mgfHash : HashFunction := Hash) : Bool :=
  let modBits := bits n
  let k := modulusLength n
  let emLen := ⌈(modBits - 1) / 8⌉
  -- step 1
  -- OpenSSL deviates from RFC 8017 §8.1.2 step 1: it accepts a signature shorter than k octets.
  if k < S.length then false
  else
    -- step 2
    let s := OS2IP(S)
    match rsavp1 n e s with
    | none => false
    | some m =>
      match I2OSP(m, emLen) with
      | none => false
      -- steps 3-4
      | some EM => emsaPssVerify Hash M EM (modBits - 1) sLen mgfHash

end Spec.RsaVerify
