module

import all RsaPss.Proofs.IdSpec
import all RsaPss.Proofs.Reduction
import RsaPss.Signer
import all RsaVerify
import all RsaVerifyTheorems
import all IntegerEncoding
import all Endian
import all CeilDiv
import all Block
import IntegerEncodingTheorems
import CeilDivTheorems
import EndianTheorems
import Mathlib.Tactic.Ring

namespace RsaPss.Proofs

open Spec.Notation Spec.Modarith Spec.RsaVerify

theorem leValue_append (xs ys : List UInt8) :
    Spec.Endian.leValue (xs ++ ys) =
      Spec.Endian.leValue xs + 256 ^ xs.length * Spec.Endian.leValue ys := by
  induction xs with
  | nil => simp [Spec.Endian.leValue]
  | cons x xs ih =>
    simp only [List.cons_append, Spec.Endian.leValue, ih, List.length_cons, Nat.pow_succ]
    simp only [UInt8.size]
    ring

theorem os2ip_cons (b : UInt8) (rest : List UInt8) :
    os2ip (b :: rest) = b.toNat * 256 ^ rest.length + os2ip rest := by
  simp only [os2ip, Spec.Endian.beValue, List.reverse_cons, leValue_append, List.length_reverse,
    Spec.Endian.leValue]
  simp only [UInt8.size]
  ring

theorem lt_of_head_lt {b : UInt8} {rest : List UInt8} {u emBits : Nat} (hu : u < 8)
    (hlen : 8 * (rest.length + 1) - u = emBits) (hb : b.toNat < 2 ^ (8 - u)) :
    os2ip (b :: rest) < 2 ^ emBits := by
  rw [os2ip_cons]
  have hr := Spec.Endian.beValue_lt rest
  simp only [UInt8.size] at hr
  have hP : (256 : Nat) ^ rest.length = 2 ^ (8 * rest.length) := by
    rw [Nat.pow_mul]
  have h1 : b.toNat * 256 ^ rest.length + os2ip rest < (b.toNat + 1) * 256 ^ rest.length := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
  have h2 : (b.toNat + 1) * 256 ^ rest.length ≤ 2 ^ (8 - u) * 256 ^ rest.length :=
    Nat.mul_le_mul_right _ hb
  have h3 : 2 ^ (8 - u) * 256 ^ rest.length = 2 ^ emBits := by
    rw [hP, ← Nat.pow_add]; congr 1; omega
  exact lt_of_lt_of_le h1 (h3 ▸ h2)

theorem emsaPssEncode_facts {Hash : Spec.HashFunction} {M salt EM : List UInt8} {emBits : Nat}
    (h : emsaPssEncode Hash M emBits salt = some EM) :
    EM.length = ⌈emBits / 8⌉ ∧ os2ip EM < 2 ^ emBits := by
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
  have hu' : emBits ≤ 8 * ⌈emBits / 8⌉ := by unfold Spec.ceilDiv; omega
  have hml := length_of_mgf1 hm
  simp only [Spec.Block.xorBytes]
  have hXl : (List.zipWith (· ^^^ ·)
      (List.replicate (⌈emBits / 8⌉ - salt.length - Hash.L - 2) (0 : UInt8) ++ [1] ++ salt)
      dbMask).length = ⌈emBits / 8⌉ - Hash.L - 1 := by
    simp only [List.length_zipWith, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, hml]
    omega
  generalize List.zipWith (· ^^^ ·)
      (List.replicate (⌈emBits / 8⌉ - salt.length - Hash.L - 2) (0 : UInt8) ++ [1] ++ salt)
      dbMask = X at hXl
  have hHl := (Hash.hash (List.replicate 8 (0 : UInt8) ++ (Hash.hash M).toList ++ salt)).length_toList
  generalize (Hash.hash (List.replicate 8 (0 : UInt8) ++ (Hash.hash M).toList ++ salt)).toList
    = Hh at hHl
  cases X with
  | nil => simp at hXl; omega
  | cons b rest =>
    simp only [List.length_cons] at hXl
    simp only [Spec.RsaVerify.clearLeftmostBits, List.cons_append, List.length_cons,
      List.length_append, hHl, List.length_nil]
    refine ⟨by omega, ?_⟩
    apply lt_of_head_lt hu
    · simp only [List.length_append, hHl, List.length_cons, List.length_nil]; omega
    · have : 2 ^ (8 - (8 * ⌈emBits / 8⌉ - emBits)) ≤ 2 ^ 8 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mod_lt b.toNat (Nat.two_pow_pos (8 - (8 * ⌈emBits / 8⌉ - emBits)))
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by simp; omega)]
      exact this

theorem mgf1_isSome (Hash : Spec.HashFunction) (seed : List UInt8) {len : Nat}
    (hlen : len < 2 ^ 32) : ∃ mask, mgf1 Hash seed len = some mask := by
  have hblocks : ∀ l : List Nat, (∀ c ∈ l, c < 2 ^ 32) →
      ∃ T, l.mapM (fun counter => do
        let C ← I2OSP(counter, 4)
        pure (Hash.hash (seed ‖ C)).toList) = some T := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons c l ih =>
      obtain ⟨T, hT⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hc : c < 256 ^ 4 := by have := hl c List.mem_cons_self; omega
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 (i2osp_isSome_of_lt hc)
      exact ⟨_, by simp only [List.mapM_cons, hC, hT]; rfl⟩
  unfold mgf1
  have hL := Hash.L_pos
  have hc : ¬ 2 ^ 32 * Hash.L < len := by
    have := Nat.mul_le_mul_left (2 ^ 32) hL
    omega
  simp only [hc, ↓reduceIte]
  have hd : ⌈len / Hash.L⌉ ≤ len := (Spec.ceilDiv_le_iff hL).2 (Nat.le_mul_of_pos_right _ hL)
  obtain ⟨T, hT⟩ := hblocks (List.range ⌈len / Hash.L⌉) fun c hc => by
    rw [List.mem_range] at hc; omega
  exact ⟨_, by rw [Option.bind_eq_bind, hT]; rfl⟩

theorem emsaPssEncode_isSome (Hash : Spec.HashFunction) (M salt : List UInt8) {emBits : Nat}
    (hc : Hash.L + salt.length + 2 ≤ ⌈emBits / 8⌉) (hlen : ⌈emBits / 8⌉ < 2 ^ 32) :
    ∃ EM, emsaPssEncode Hash M emBits salt = some EM := by
  unfold emsaPssEncode
  dsimp only
  simp only [show ¬ ⌈emBits / 8⌉ < Hash.L + salt.length + 2 by omega, ↓reduceDIte]
  obtain ⟨mask, hm⟩ := mgf1_isSome Hash
    (Hash.hash ((List.replicate 8 (0 : UInt8) ++ (Hash.hash M).toList) ++ salt)).toList
    (len := ⌈emBits / 8⌉ - Hash.L - 1) (by omega)
  split
  · rename_i h; rw [hm] at h; cases h
  · exact ⟨_, rfl⟩

theorem pssVerifyWith_pssSignWith_id {L : Nat} (hL : 0 < L) (f : List UInt8 → Vector UInt8 L)
    {n e d : Nat} (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) (hok : publicKeyOk n e = true)
    (hinv : ∀ x < n, Nat.powMod (Nat.powMod x e n) d n = x) (salt M : List UInt8)
    (hsalt : salt.length = L) :
    pssVerifyWith (m := Id) f n e M (pssSignWith (m := Id) f ⟨n, d⟩ salt M) L = true := by
  have hb16 : bits n ≤ 16384 := by
    simp only [publicKeyOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.2
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [bits] at hbits; omega
    · exact h
  have hEMlen : 2 * L + 2 ≤ ⌈(bits n - 1) / 8⌉ := by unfold Spec.ceilDiv; omega
  have hEMlen' : ⌈(bits n - 1) / 8⌉ ≤ 2048 := by unfold Spec.ceilDiv; omega
  obtain ⟨EM, hEM⟩ := emsaPssEncode_isSome (hashFn hL f) M salt (emBits := bits n - 1)
    (by simp only [hashFn]; omega) (by omega)
  obtain ⟨hlen, hlt⟩ := emsaPssEncode_facts hEM
  have h2n : 2 ^ (bits n - 1) ≤ n := by
    have := (bits_le_iff n (bits n - 1)).not.1 (by omega)
    omega
  have hm : os2ip EM < n := lt_of_lt_of_le hlt h2n
  have hs : Nat.powMod (os2ip EM) d n < n := by
    rw [Nat.powMod_def]; exact Nat.mod_lt _ hn
  have hk : n < 256 ^ modulusLength n := by
    have := (bits_le_iff n (8 * modulusLength n)).1 (by unfold modulusLength Spec.ceilDiv; omega)
    rwa [Nat.pow_mul] at this
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 (i2osp_isSome_of_lt (lt_trans hs hk))
  have hsign : pssSignWith (m := Id) f ⟨n, d⟩ salt M = S := by
    unfold pssSignWith
    dsimp only [bind, pure]
    rw [emsaPssEncodeWith_id hL f, hEM]
    dsimp only
    unfold modulusLength at hS
    rw [hS]; rfl
  rw [hsign, pssVerifyWith_id hL f]
  have hv : rsavp1 n e (os2ip S) = some (os2ip EM) := by
    rw [os2ip_i2osp hS]
    simp only [rsavp1, hok, hs, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq]
    have := hinv _ hm
    rw [Nat.powMod_def, Nat.powMod_def, ← Nat.pow_mod, ← Nat.pow_mul] at this ⊢
    rw [Nat.mul_comm]; exact this
  have hback : I2OSP(os2ip EM, ⌈(bits n - 1) / 8⌉) = some EM :=
    (i2osp_eq_some_iff _ _ _).2 ⟨hlen, rfl⟩
  have := emsaPssVerify_emsaPssEncode (hashFn hL f) M salt EM _ hEM
  rw [hsalt] at this
  simp only [pssVerify, length_i2osp hS, hv, hback, this, Nat.lt_irrefl, ↓reduceIte]

end RsaPss.Proofs
