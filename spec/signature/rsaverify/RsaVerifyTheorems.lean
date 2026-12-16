module

public import RsaVerify
import IntegerEncodingTheorems
import BlockTheorems
import all Block
import all CeilDiv
import all HashFunction
import all IntegerEncoding
import all RsaVerify
import all Algorithms.Hashes
import all Endian
import all Notation
import all Sha1
import all Sha2
import all Asn1

/-!
# RSA signatures: theorems and examples for `RsaVerify.lean`

Sources:
- Examples: RSA Laboratories' PKCS #1 v2.1 test vectors (`pss-int.txt`, and Example 1.4 of
  `pkcs1v15sign-vectors.txt` and `pss-vect.txt`)
-/

namespace Spec.RsaVerify

open Spec.Notation Spec.Modarith Spec.Block
open Spec.Algorithms (DigestAlgorithm)

/-! ## Signing

The theorems below check verification against signing, which the TLS client does not do.

Sources: [RFC 8017](https://www.rfc-editor.org/rfc/rfc8017):
- `ValidKeyPair`: what `e * d == 1 (mod \lambda(n))` of
  [§3.2](https://www.rfc-editor.org/rfc/rfc8017#section-3.2) gives when `n` is a product of
  distinct primes ([§3.1](https://www.rfc-editor.org/rfc/rfc8017#section-3.1))
- `PrivateKey`: the two representations of `K` in
  [§3.2](https://www.rfc-editor.org/rfc/rfc8017#section-3.2) (the second written for `u = 2`)
- `rsasp1`: [§5.2.1](https://www.rfc-editor.org/rfc/rfc8017#section-5.2.1) (step 2b written for
  `u = 2`)
- `pkcs1Sign`: [§8.2.1](https://www.rfc-editor.org/rfc/rfc8017#section-8.2.1)
- `emsaPssEncode`: [§9.1.1](https://www.rfc-editor.org/rfc/rfc8017#section-9.1.1)
- `pssSign`: [§8.1.1](https://www.rfc-editor.org/rfc/rfc8017#section-8.1.1)
-/

/-- Every message representative `m < n` comes back after the exponents `d` and `e`. -/
public def ValidKeyPair (n e d : Nat) : Prop := ∀ m, m < n → m ^ (d * e) mod n = m

/-- The private key `K`. -/
public inductive PrivateKey where
  /-- `(n, d)`. -/
  | pair (n d : Nat)
  /-- `(p, q, dP, dQ, qInv)`, with `n = p * q`. -/
  | quintuple (p q dP dQ qInv : Nat)

public def PrivateKey.n : PrivateKey → Nat
  | .pair n _ => n
  | .quintuple p q _ _ _ => p * q

/-- `RSASP1 (K, m)`, with `none` as "message representative out of range". -/
public def rsasp1 (K : PrivateKey) (m : Nat) : Option Nat :=
  if m < K.n then
    match K with
    | .pair n d => some (Nat.powMod m d n)
    | .quintuple p q dP dQ qInv =>
      let s₁ := Nat.powMod m dP p
      let s₂ := Nat.powMod m dQ q
      -- `s₁ - s₂` can be negative, and `Int`'s `%` by a positive `p` is in `[0, p - 1]`.
      let h := ((s₁ - s₂ : Int) * qInv % p).toNat
      some (s₂ + q * h)
  else none

/-- `RSASSA-PKCS1-V1_5-SIGN (K, M)`, with `none` as "RSA modulus too short" or an error of
RSASP1 or I2OSP. -/
public def pkcs1Sign (a : DigestAlgorithm) (K : PrivateKey) (M : List UInt8) : Option (List UInt8) := do
  let k := modulusLength K.n
  -- step 1
  let EM ← emsaPkcs1Encode a M k
  -- step 2
  let m := OS2IP(EM)
  let s ← rsasp1 K m
  I2OSP(s, k)

/-- `EMSA-PSS-ENCODE (M, emBits)`, with `salt` the random octet string of step 4 and `none` as
"encoding error". -/
public def emsaPssEncode (Hash : HashFunction) (M : List UInt8) (emBits : Nat) (salt : List UInt8) :
    Option (List UInt8) :=
  let hLen := Hash.L
  let emLen := ⌈emBits / 8⌉
  -- step 2
  let mHash := (Hash.hash M).toList
  -- step 3
  if hc : emLen < hLen + salt.length + 2 then none
  else
    -- step 5
    let M' := List.replicate 8 (0x00 : UInt8) ‖ mHash ‖ salt
    -- step 6
    let H := (Hash.hash M').toList
    -- step 7
    let PS := List.replicate (emLen - salt.length - hLen - 2) (0x00 : UInt8)
    -- step 8
    let DB := PS ‖ [0x01] ‖ salt
    -- step 9
    match h : mgf1 Hash H (emLen - hLen - 1) with
    | none => none
    | some dbMask =>
      -- step 10
      let maskedDB := xorBytes DB dbMask (by
        simp only [DB, PS, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil, length_of_mgf1 h]
        omega)
      -- step 11
      let maskedDB := clearLeftmostBits (8 * emLen - emBits) maskedDB
      -- step 12
      some (maskedDB ‖ H ‖ [0xbc])

/-- `RSASSA-PSS-SIGN (K, M)`, with `salt` the random octet string of EMSA-PSS-ENCODE. -/
public def pssSign (Hash : HashFunction) (K : PrivateKey) (M salt : List UInt8) :
    Option (List UInt8) := do
  let modBits := bits K.n
  let k := modulusLength K.n
  -- step 1
  let EM ← emsaPssEncode Hash M (modBits - 1) salt
  -- step 2
  let m := OS2IP(EM)
  let s ← rsasp1 K m
  I2OSP(s, k)


/-! ## Theorems -/

/-- For a valid key pair, RSAVP1 gives back the message representative that RSASP1 signed. -/
public theorem rsavp1_rsasp1 (n e d m : Nat) (hk : ValidKeyPair n e d) (he : publicKeyOk n e)
    (hm : m < n) : (rsasp1 (.pair n d) m).bind (rsavp1 n e) = some m := by
  have hs : Nat.powMod m d n < n := by
    rw [Nat.powMod_def]; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le m) hm)
  simp only [rsasp1, PrivateKey.n, hm, ↓reduceIte, Option.bind_some, rsavp1, he, hs,
    decide_true, Bool.and_self]
  congr 1
  rw [Nat.powMod_def, Nat.powMod_def, ← Nat.pow_mod, ← Nat.pow_mul]
  exact hk m hm

/-- For a valid key pair, RSASSA-PKCS1-V1_5-VERIFY accepts the output of RSASSA-PKCS1-V1_5-SIGN. -/
public theorem pkcs1Verify_pkcs1Sign (a : DigestAlgorithm) (n e d : Nat) (M S : List UInt8)
    (hk : ValidKeyPair n e d) (he : publicKeyOk n e) (hS : pkcs1Sign a (.pair n d) M = some S) :
    pkcs1Verify a n e M S = some true := by
  simp only [pkcs1Sign, PrivateKey.n, Option.bind_eq_bind, Option.bind_eq_some_iff] at hS
  obtain ⟨EM, hEM, s, hs, hi⟩ := hS
  have hm : OS2IP(EM) < n := by
    unfold rsasp1 at hs; split at hs
    · assumption
    · cases hs
  have hlen : EM.length = modulusLength n := by
    unfold emsaPkcs1Encode at hEM
    dsimp only at hEM
    split at hEM
    · cases hEM
    · rename_i hle
      simp only [Option.some.injEq] at hEM
      subst hEM
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate] at hle ⊢
      omega
  have hv : rsavp1 n e s = some OS2IP(EM) := by
    have := rsavp1_rsasp1 n e d _ hk he hm
    rw [hs, Option.bind_some] at this
    exact this
  have hback : I2OSP(OS2IP(EM), modulusLength n) = some EM :=
    (i2osp_eq_some_iff _ _ _).2 ⟨hlen, rfl⟩
  simp [pkcs1Verify, length_i2osp hi, os2ip_i2osp hi, hv, hback, hEM]

/-- EMSA-PSS-VERIFY accepts the output of EMSA-PSS-ENCODE, at the salt length. -/
public theorem emsaPssVerify_emsaPssEncode (Hash : HashFunction) (M salt EM : List UInt8) (emBits : Nat)
    (h : emsaPssEncode Hash M emBits salt = some EM) :
    emsaPssVerify Hash M EM emBits salt.length = true := by
  have hlenClear : ∀ u l, (clearLeftmostBits u l).length = l.length := by
    intro u l; cases l <;> rfl
  have htoNat : ∀ u (b : UInt8),
      (UInt8.ofNat (b.toNat % 2 ^ (8 - u))).toNat = b.toNat % 2 ^ (8 - u) := by
    intro u b
    have : 2 ^ (8 - u) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mod_lt b.toNat (Nat.two_pow_pos (8 - u))
    exact Nat.mod_eq_of_lt (by omega)
  have hidem : ∀ u l, clearLeftmostBits u (clearLeftmostBits u l) = clearLeftmostBits u l := by
    intro u l
    cases l with
    | nil => rfl
    | cons b rest =>
      simp only [clearLeftmostBits, List.cons.injEq, and_true]
      apply UInt8.toNat_inj.mp
      rw [htoNat, htoNat, Nat.mod_mod]
  have hunmask : ∀ u (a m : List UInt8), a.length = m.length →
      clearLeftmostBits u (List.zipWith (· ^^^ ·)
          (clearLeftmostBits u (List.zipWith (· ^^^ ·) a m)) m)
        = clearLeftmostBits u a := by
    intro u a m ha
    cases a with
    | nil => cases m <;> simp_all [clearLeftmostBits]
    | cons b rest =>
      cases m with
      | nil => simp at ha
      | cons c ms =>
        simp only [List.zipWith_cons_cons, clearLeftmostBits, List.cons.injEq]
        constructor
        · apply UInt8.toNat_inj.mp
          rw [htoNat, UInt8.toNat_xor, htoNat, UInt8.toNat_xor]
          simp only [Nat.xor_mod_two_pow, Nat.mod_mod]
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, htoNat]
        · have hl : rest.length = ms.length := by simpa using ha
          clear ha
          induction rest generalizing ms with
          | nil => cases ms <;> simp_all
          | cons x xs ih =>
            cases ms with
            | nil => simp at hl
            | cons y ys =>
              simp only [List.zipWith_cons_cons, UInt8.xor_assoc, UInt8.xor_self,
                UInt8.xor_zero, List.cons.injEq, true_and]
              exact ih ys (by simpa using hl)
  unfold emsaPssEncode at h
  dsimp only at h
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i dbMask hm
  simp only [Option.some.injEq] at h
  subst h
  have hu : 8 * ⌈emBits / 8⌉ - emBits < 8 := by unfold Spec.ceilDiv; omega
  have hml := length_of_mgf1 hm
  simp only [xorBytes]
  have hHl : (Hash.hash (List.replicate 8 (0 : UInt8) ‖ (Hash.hash M).toList ‖ salt)).toList.length
      = Hash.L :=
    Vector.length_toList
  generalize hH : (Hash.hash (List.replicate 8 (0 : UInt8) ‖ (Hash.hash M).toList ‖ salt)).toList
    = H at hm hHl ⊢
  generalize hX : clearLeftmostBits (8 * ⌈emBits / 8⌉ - emBits) _ = X
  have hXl : X.length = ⌈emBits / 8⌉ - Hash.L - 1 := by
    rw [← hX, hlenClear, List.length_zipWith]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, hml]
    omega
  have hEMl : (X ‖ H ‖ [0xbc]).length = ⌈emBits / 8⌉ := by
    simp only [List.length_append, hXl, hHl, List.length_cons, List.length_nil]
    omega
  have htake : (X ‖ H ‖ [0xbc]).take (⌈emBits / 8⌉ - Hash.L - 1) = X := by
    rw [← hXl, List.append_assoc, List.take_left]
  have hdrop : ((X ‖ H ‖ [0xbc]).drop (⌈emBits / 8⌉ - Hash.L - 1)).take Hash.L = H := by
    rw [← hXl, List.append_assoc, List.drop_left, ← hHl, List.take_left]
  generalize hp : ⌈emBits / 8⌉ - salt.length - Hash.L - 2 = p at hX
  have hparts : (List.replicate p (0 : UInt8) ++ [1] ++ salt).drop (p + 1) = salt
      ∧ (List.replicate p (0 : UInt8) ++ [1] ++ salt).take p = List.replicate p 0
      ∧ (List.replicate p (0 : UInt8) ++ [1] ++ salt)[p]? = some 1 := by
    clear hp hX
    induction p with
    | zero => simp
    | succ p ih => simp_all [List.replicate_succ]
  have hDB : clearLeftmostBits (8 * ⌈emBits / 8⌉ - emBits)
      (List.replicate p (0 : UInt8) ‖ [1] ‖ salt) = List.replicate p (0 : UInt8) ‖ [1] ‖ salt := by
    have h2 : 2 ≤ 2 ^ (8 - (8 * ⌈emBits / 8⌉ - emBits)) := by
      have := Nat.pow_le_pow_right (n := 2) (by decide)
        (show 1 ≤ 8 - (8 * ⌈emBits / 8⌉ - emBits) by omega)
      simpa using this
    cases p with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons_append, clearLeftmostBits,
        List.cons.injEq, and_true]
      apply UInt8.toNat_inj.mp
      rw [htoNat]
      exact Nat.mod_eq_of_lt (by simp; omega)
    | succ p =>
      simp only [List.replicate_succ, List.cons_append, clearLeftmostBits, List.cons.injEq,
        and_true]
      apply UInt8.toNat_inj.mp
      rw [htoNat]
      exact Nat.mod_eq_of_lt (by simp; omega)
  have hunX : clearLeftmostBits (8 * ⌈emBits / 8⌉ - emBits) (List.zipWith (· ^^^ ·) X dbMask)
      = List.replicate p (0 : UInt8) ‖ [1] ‖ salt := by
    rw [← hX, hunmask _ _ _ (by simp [hml]; omega), hDB]
  have hclearX : clearLeftmostBits (8 * ⌈emBits / 8⌉ - emBits) X = X := by
    rw [← hX, hidem]
  have hlenDB : (List.replicate p (0 : UInt8) ‖ [1] ‖ salt).length - salt.length = p + 1 := by
    simp; omega
  have hp' : ⌈emBits / 8⌉ - Hash.L - salt.length - 2 = p := by omega
  simp only [emsaPssVerify, hEMl, ne_eq, not_true_eq_false, ite_false, hc, htake, hdrop,
    hm, hclearX, hunX, hlenDB, hp', hparts.1, hparts.2.1, hparts.2.2, hH]
  simp

/-- For a valid key pair, RSASSA-PSS-VERIFY accepts the output of RSASSA-PSS-SIGN. -/
public theorem pssVerify_pssSign (Hash : HashFunction) (n e d : Nat) (M salt S : List UInt8)
    (hk : ValidKeyPair n e d) (he : publicKeyOk n e)
    (hS : pssSign Hash (.pair n d) M salt = some S) :
    pssVerify Hash n e M S salt.length = true := by
  simp only [pssSign, PrivateKey.n, Option.bind_eq_bind, Option.bind_eq_some_iff] at hS
  obtain ⟨EM, hEM, s, hs, hi⟩ := hS
  have hm : OS2IP(EM) < n := by
    unfold rsasp1 at hs; split at hs
    · assumption
    · cases hs
  have hlen : EM.length = ⌈(bits n - 1) / 8⌉ := by
    unfold emsaPssEncode at hEM
    dsimp only at hEM
    split at hEM
    · cases hEM
    rename_i hc
    split at hEM
    · cases hEM
    rename_i dbMask hmgf
    simp only [Option.some.injEq] at hEM
    subst hEM
    have hlc : ∀ u l, (clearLeftmostBits u l).length = l.length := by
      intro u l; cases l <;> rfl
    simp only [List.length_append, hlc, length_xorBytes, List.length_replicate,
      List.length_cons, List.length_nil, Vector.length_toList]
    omega
  have hv : rsavp1 n e s = some OS2IP(EM) := by
    have := rsavp1_rsasp1 n e d _ hk he hm
    rw [hs, Option.bind_some] at this
    exact this
  have hback : I2OSP(OS2IP(EM), ⌈(bits n - 1) / 8⌉) = some EM :=
    (i2osp_eq_some_iff _ _ _).2 ⟨hlen, rfl⟩
  simp [pssVerify, length_i2osp hi, os2ip_i2osp hi, hv, hback,
    emsaPssVerify_emsaPssEncode Hash M salt EM _ hEM]

/-! ## Examples -/

-- `pss-int.txt`: SHA-1, a 20-octet salt and `emBits = 1023`.
example :
    let M : List UInt8 := [0x85, 0x9e, 0xef, 0x2f, 0xd7, 0x8a, 0xca, 0x00, 0x30, 0x8b, 0xdc, 0x47,
      0x11, 0x93, 0xbf, 0x55, 0xbf, 0x9d, 0x78, 0xdb, 0x8f, 0x8a, 0x67, 0x2b, 0x48, 0x46, 0x34,
      0xf3, 0xc9, 0xc2, 0x6e, 0x64, 0x78, 0xae, 0x10, 0x26, 0x0f, 0xe0, 0xdd, 0x8c, 0x08, 0x2e,
      0x53, 0xa5, 0x29, 0x3a, 0xf2, 0x17, 0x3c, 0xd5, 0x0c, 0x6d, 0x5d, 0x35, 0x4f, 0xeb, 0xf7,
      0x8b, 0x26, 0x02, 0x1c, 0x25, 0xc0, 0x27, 0x12, 0xe7, 0x8c, 0xd4, 0x69, 0x4c, 0x9f, 0x46,
      0x97, 0x77, 0xe4, 0x51, 0xe7, 0xf8, 0xe9, 0xe0, 0x4c, 0xd3, 0x73, 0x9c, 0x6b, 0xbf, 0xed,
      0xae, 0x48, 0x7f, 0xb5, 0x56, 0x44, 0xe9, 0xca, 0x74, 0xff, 0x77, 0xa5, 0x3c, 0xb7, 0x29,
      0x80, 0x2f, 0x6e, 0xd4, 0xa5, 0xff, 0xa8, 0xba, 0x15, 0x98, 0x90, 0xfc]
    let salt : List UInt8 := [0xe3, 0xb5, 0xd5, 0xd0, 0x02, 0xc1, 0xbc, 0xe5, 0x0c, 0x2b, 0x65,
      0xef, 0x88, 0xa1, 0x88, 0xd8, 0x3b, 0xce, 0x7e, 0x61]
    let EM : List UInt8 := [0x66, 0xe4, 0x67, 0x2e, 0x83, 0x6a, 0xd1, 0x21, 0xba, 0x24, 0x4b, 0xed,
      0x65, 0x76, 0xb8, 0x67, 0xd9, 0xa4, 0x47, 0xc2, 0x8a, 0x6e, 0x66, 0xa5, 0xb8, 0x7d, 0xee,
      0x7f, 0xbc, 0x7e, 0x65, 0xaf, 0x50, 0x57, 0xf8, 0x6f, 0xae, 0x89, 0x84, 0xd9, 0xba, 0x7f,
      0x96, 0x9a, 0xd6, 0xfe, 0x02, 0xa4, 0xd7, 0x5f, 0x74, 0x45, 0xfe, 0xfd, 0xd8, 0x5b, 0x6d,
      0x3a, 0x47, 0x7c, 0x28, 0xd2, 0x4b, 0xa1, 0xe3, 0x75, 0x6f, 0x79, 0x2d, 0xd1, 0xdc, 0xe8,
      0xca, 0x94, 0x44, 0x0e, 0xcb, 0x52, 0x79, 0xec, 0xd3, 0x18, 0x3a, 0x31, 0x1f, 0xc8, 0x96,
      0xda, 0x1c, 0xb3, 0x93, 0x11, 0xaf, 0x37, 0xea, 0x4a, 0x75, 0xe2, 0x4b, 0xdb, 0xfd, 0x5c,
      0x1d, 0xa0, 0xde, 0x7c, 0xec, 0xdf, 0x1a, 0x89, 0x6f, 0x9d, 0x8b, 0xc8, 0x16, 0xd9, 0x7c,
      0xd7, 0xa2, 0xc4, 0x3b, 0xad, 0x54, 0x6f, 0xbe, 0x8c, 0xfe, 0xbc]
    emsaPssEncode Spec.Sha1.hashFunction M 1023 salt = some EM
      ∧ emsaPssVerify Spec.Sha1.hashFunction M EM 1023 20 = true
      ∧ emsaPssVerify Spec.Sha1.hashFunction M EM 1023 19 = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

-- Example 1.4 of `pkcs1v15sign-vectors.txt` and of `pss-vect.txt`, with the same key and message.
example :
    let n := OS2IP([0xa5, 0x6e, 0x4a, 0x0e, 0x70, 0x10, 0x17, 0x58, 0x9a, 0x51, 0x87, 0xdc, 0x7e,
      0xa8, 0x41, 0xd1, 0x56, 0xf2, 0xec, 0x0e, 0x36, 0xad, 0x52, 0xa4, 0x4d, 0xfe, 0xb1, 0xe6,
      0x1f, 0x7a, 0xd9, 0x91, 0xd8, 0xc5, 0x10, 0x56, 0xff, 0xed, 0xb1, 0x62, 0xb4, 0xc0, 0xf2,
      0x83, 0xa1, 0x2a, 0x88, 0xa3, 0x94, 0xdf, 0xf5, 0x26, 0xab, 0x72, 0x91, 0xcb, 0xb3, 0x07,
      0xce, 0xab, 0xfc, 0xe0, 0xb1, 0xdf, 0xd5, 0xcd, 0x95, 0x08, 0x09, 0x6d, 0x5b, 0x2b, 0x8b,
      0x6d, 0xf5, 0xd6, 0x71, 0xef, 0x63, 0x77, 0xc0, 0x92, 0x1c, 0xb2, 0x3c, 0x27, 0x0a, 0x70,
      0xe2, 0x59, 0x8e, 0x6f, 0xf8, 0x9d, 0x19, 0xf1, 0x05, 0xac, 0xc2, 0xd3, 0xf0, 0xcb, 0x35,
      0xf2, 0x92, 0x80, 0xe1, 0x38, 0x6b, 0x6f, 0x64, 0xc4, 0xef, 0x22, 0xe1, 0xe1, 0xf2, 0x0d,
      0x0c, 0xe8, 0xcf, 0xfb, 0x22, 0x49, 0xbd, 0x9a, 0x21, 0x37])
    let M : List UInt8 := [0xbc, 0x65, 0x67, 0x47, 0xfa, 0x9e, 0xaf, 0xb3, 0xf0]
    let S : List UInt8 := [0x45, 0x60, 0x7a, 0xd6, 0x11, 0xcf, 0x57, 0x47, 0xa4, 0x1a, 0xc9, 0x4d,
      0x0f, 0xfe, 0xc8, 0x78, 0xbd, 0xaf, 0x63, 0xf6, 0xb5, 0x7a, 0x4b, 0x08, 0x8b, 0xf3, 0x6e,
      0x34, 0xe1, 0x09, 0xf8, 0x40, 0xf2, 0x4b, 0x74, 0x2a, 0xda, 0x16, 0x10, 0x2d, 0xab, 0xf9,
      0x51, 0xcb, 0xc4, 0x4f, 0x89, 0x82, 0xe9, 0x4e, 0xd4, 0xcd, 0x09, 0x44, 0x8d, 0x20, 0xec,
      0x0e, 0xfa, 0x73, 0x54, 0x5f, 0x80, 0xb6, 0x54, 0x06, 0xbe, 0xd6, 0x19, 0x4a, 0x61, 0xc3,
      0x40, 0xb4, 0xad, 0x15, 0x68, 0xcb, 0xb7, 0x58, 0x51, 0x04, 0x9f, 0x11, 0xaf, 0x17, 0x34,
      0x96, 0x40, 0x76, 0xe0, 0x20, 0x29, 0xae, 0xe2, 0x00, 0xe4, 0x0e, 0x80, 0xbe, 0x0f, 0x43,
      0x61, 0xf6, 0x98, 0x41, 0xc4, 0xf9, 0x2a, 0x44, 0x50, 0xa2, 0x28, 0x6d, 0x43, 0x28, 0x9b,
      0x40, 0x55, 0x54, 0xc5, 0x4d, 0x25, 0xc6, 0xec, 0xb5, 0x84, 0xf4]
    let S' : List UInt8 := [0x46, 0x09, 0x79, 0x3b, 0x23, 0xe9, 0xd0, 0x93, 0x62, 0xdc, 0x21, 0xbb,
      0x47, 0xda, 0x0b, 0x4f, 0x3a, 0x76, 0x22, 0x64, 0x9a, 0x47, 0xd4, 0x64, 0x01, 0x9b, 0x9a,
      0xea, 0xfe, 0x53, 0x35, 0x9c, 0x17, 0x8c, 0x91, 0xcd, 0x58, 0xba, 0x6b, 0xcb, 0x78, 0xbe,
      0x03, 0x46, 0xa7, 0xbc, 0x63, 0x7f, 0x4b, 0x87, 0x3d, 0x4b, 0xab, 0x38, 0xee, 0x66, 0x1f,
      0x19, 0x96, 0x34, 0xc5, 0x47, 0xa1, 0xad, 0x84, 0x42, 0xe0, 0x3d, 0xa0, 0x15, 0xb1, 0x36,
      0xe5, 0x43, 0xf7, 0xab, 0x07, 0xc0, 0xc1, 0x3e, 0x42, 0x25, 0xb8, 0xde, 0x8c, 0xce, 0x25,
      0xd4, 0xf6, 0xeb, 0x84, 0x00, 0xf8, 0x1f, 0x7e, 0x18, 0x33, 0xb7, 0xee, 0x6e, 0x33, 0x4d,
      0x37, 0x09, 0x64, 0xca, 0x79, 0xfd, 0xb8, 0x72, 0xb4, 0xd7, 0x52, 0x23, 0xb5, 0xee, 0xb0,
      0x81, 0x01, 0x59, 0x1f, 0xb5, 0x32, 0xd1, 0x55, 0xa6, 0xde, 0x87]
    pkcs1Verify .sha1 n 65537 M S = some true
      ∧ pssVerify Spec.Sha1.hashFunction n 65537 M S' 20 = true
      ∧ pkcs1Verify .sha1 n 65537 M S' = some false
      ∧ pssVerify Spec.Sha1.hashFunction n 65537 M S 20 = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

-- The two forms of the key `p = 61`, `q = 53`, `e = 17`, `d = 2753` give the same signature.
example : rsasp1 (.pair 3233 2753) 65 = some 588
    ∧ rsasp1 (.quintuple 61 53 53 49 38) 65 = some 588
    ∧ rsavp1 3233 17 588 = some 65
    ∧ rsasp1 (.pair 3233 2753) 3233 = none ∧ rsasp1 (.quintuple 61 53 53 49 38) 3233 = none
    ∧ rsavp1 3233 17 3233 = none := by
  decide +kernel

-- The keys that RSAVP1 accepts: `e = 1`, but not `e = n` or an even `n`, and the limits on the
-- sizes of `n` and `e`.
example : publicKeyOk 3233 1 ∧ ¬ publicKeyOk 3233 3233 ∧ ¬ publicKeyOk 3234 17
    ∧ publicKeyOk (2 ^ 16384 - 1) 65537 ∧ ¬ publicKeyOk (2 ^ 16384 + 1) 65537
    ∧ publicKeyOk (2 ^ 3072 - 1) (2 ^ 64 + 1) ∧ ¬ publicKeyOk (2 ^ 3072 + 1) (2 ^ 64 + 1)
    ∧ publicKeyOk (2 ^ 3072 + 1) (2 ^ 64 - 1) := by
  decide +kernel

-- `n = 55 = 5 * 11`, `\lambda(55) = 20`, `e = 3`: `d = 7` is valid (`3 * 7 == 1 (mod 20)`),
-- `d = 3` is not.
example : ValidKeyPair 55 3 7 ∧ ¬ ValidKeyPair 55 3 3 := by
  unfold ValidKeyPair; decide

example : modulusLength 3233 = 2 ∧ modulusLength 255 = 1 ∧ modulusLength 256 = 2
    ∧ modulusLength (2 ^ 2048 - 1) = 256 := by
  decide +kernel

-- Two blocks for 22 octets, the empty mask, and "mask too long".
example : mgf1 Spec.Sha1.hashFunction [0x61] 22 = some
      ((Spec.Sha1.sha1 [0x61, 0, 0, 0, 0]).toList
        ++ (Spec.Sha1.sha1 [0x61, 0, 0, 0, 1]).toList.take 2)
    ∧ mgf1 Spec.Sha1.hashFunction [0x61] 0 = some []
    ∧ mgf1 Spec.Sha1.hashFunction [] (2 ^ 32 * 20 + 1) = none := by
  decide +kernel

-- §9.2 Note 1: the encodings of the `DigestInfo` of SHA-1 and SHA-256 are these octets followed by
-- the hash value; SHA3-256's has the OID of `id-sha3-256`.
example :
    let H := Spec.Sha2.hash .sha256 [] |>.toList
    digestInfo .sha1 (Spec.Sha1.sha1 []).toList = [0x30, 0x21, 0x30, 0x09, 0x06, 0x05, 0x2b,
        0x0e, 0x03, 0x02, 0x1a, 0x05, 0x00, 0x04, 0x14] ++ (Spec.Sha1.sha1 []).toList
    ∧ digestInfo .sha256 H = [0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65,
        0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20] ++ H
    ∧ digestInfo .sha3_256 H = [0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65,
        0x03, 0x04, 0x02, 0x08, 0x05, 0x00, 0x04, 0x20] ++ H := by
  decide +kernel

-- With SHA-256, `tLen = 51`, so `emLen = 62` is the shortest encoding, and `k = 2` is too short.
example : emsaPkcs1Encode .sha256 [] 61 = none
    ∧ emsaPkcs1Encode .sha256 [] 62 = some ([0x00, 0x01] ++ List.replicate 8 0xff ++ [0x00]
      ++ digestInfo .sha256 (Spec.Sha2.hash .sha256 []).toList)
    ∧ pkcs1Verify .sha256 3233 17 [] [0x01, 0x02] = none := by
  decide +kernel

example : clearLeftmostBits 1 [0xff, 0xff] = [0x7f, 0xff] ∧ clearLeftmostBits 0 [0xff] = [0xff]
    ∧ clearLeftmostBits 8 [0xff] = [0x00] := by
  decide

-- SHA-1 with a 20-octet salt needs `emLen ≥ 42`, so `emBits = 328` does not encode.
example :
    let EM := (emsaPssEncode Spec.Sha1.hashFunction [] 329 (List.replicate 20 7)).getD []
    EM.length = 42
      ∧ emsaPssVerify Spec.Sha1.hashFunction [] EM 329 20 = true
      ∧ emsaPssVerify Spec.Sha1.hashFunction [] (EM.dropLast ++ [0xcc]) 329 20 = false
      ∧ emsaPssVerify Spec.Sha1.hashFunction [] (0 :: EM) 329 20 = false
      ∧ (emsaPssEncode Spec.Sha1.hashFunction [] 328 (List.replicate 20 7)).isNone := by
  decide +kernel

end Spec.RsaVerify
