module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Tactic
import all RsaPss.Proofs.Machine.Inv
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import IntegerEncodingTheorems
import all RsaVerify

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

variable {L n e y : Nat}

def resultVal (n e y : Nat) (S : List UInt8) (T : Table L) : Nat :=
  if y = 0 then 0
  else if Nat.gcd y n ≠ 1 then invertByFactor n e (Nat.gcd y n) y
  else extract n e y S T

theorem bytesOf_inj {a b : Nat} (ha : a < n) (hb : b < n) : bytesOf n a = bytesOf n b ↔ a = b := by
  constructor
  · intro h
    rw [← (bytesOf_spec n ha).2, ← (bytesOf_spec n hb).2, h]
  · rintro rfl; rfl

theorem findVal_idx {T : Table L} (hT : ∀ X h x y', (X, h, some (x, y')) ∈ T → x < n ∧ y' < n)
    {m : Nat} (hm : m < n) :
    findVal (T.filterMap (idx L n)) (bytesOf n m) =
      (embeddedAt T m).elim (.num 0) (fun x => .bytes (bytesOf n x)) := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    have ih' := ih fun X h x y' hm' => hT X h x y' (List.mem_cons_of_mem _ hm')
    obtain ⟨X, h, _ | ⟨x, y'⟩⟩ := a
    · rw [List.filterMap_cons_none rfl]
      simpa only [embeddedAt, List.findSome?_cons] using ih'
    · have hxy := hT X h x y' List.mem_cons_self
      rw [List.filterMap_cons_some (f := idx L n) (b := (bytesOf n y', bytesOf n x)) rfl]
      simp only [findVal, embeddedAt, List.find?_cons, List.findSome?_cons] at ih' ⊢
      by_cases hy : y' = m
      · subst hy; simp
      · have : bytesOf n y' ≠ bytesOf n m := fun h' => hy ((bytesOf_inj hxy.2 hm).1 h')
        simp only [this, decide_false, hy, if_false]
        exact ih'

theorem embeddedAt_mem {T : Table L} {m x : Nat} (h : embeddedAt T m = some x) :
    ∃ X h y', (X, h, some (x, y')) ∈ T := by
  induction T with
  | nil => simp [embeddedAt] at h
  | cons a T ih =>
    obtain ⟨X, hh, _ | ⟨x', y'⟩⟩ := a
    · simp only [embeddedAt, List.findSome?_cons] at h
      obtain ⟨X', h', y'', hm⟩ := ih h
      exact ⟨X', h', y'', List.mem_cons_of_mem _ hm⟩
    · simp only [embeddedAt, List.findSome?_cons] at h
      split_ifs at h with hy
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨X, hh, y', List.mem_cons_self⟩
      · obtain ⟨X', h', y'', hm⟩ := ih h
        exact ⟨X', h', y'', List.mem_cons_of_mem _ hm⟩

theorem support_seq_seq {a b c : Stmt} {v u : View} (hu : u ∈ support (execR (.seq a (.seq b c)) v)) :
    ∃ w₁ ∈ support (execR a v), ∃ w₂ ∈ support (execR b w₁), u ∈ support (execR c w₂) := by
  simp only [execR, support_bind, Set.mem_iUnion, exists_prop] at hu
  exact hu

theorem verify_203 {w : View} {S : List UInt8} {k : Nat} (hS : w.1 201 = .bytes S)
    (hK : w.1 cK = .num k) :
    ∀ u ∈ support (execR Inverter.verify w), u.1 203 = .num (if k < S.length then 1 else 0) := by
  intro u hu
  obtain ⟨w₁, h₁, w₂, h₂, h₃⟩ := support_seq_seq (a := .op 202 .length [201])
    (b := .op 203 .lt [cK, 202]) hu
  rw [(execR_frame _ _ u h₃).1 203 (by decide +kernel)]
  simp only [execR, support_pure, Set.mem_singleton_iff] at h₁ h₂
  subst h₁ h₂
  by_cases h : k < S.length <;> simp [upd, Op.eval, hS, hK, h]

theorem result_spec (hn : 0 < n) {w : View} {T : Table L} {t : Nat} (hG : Good L n e y w T t)
    {S : List UInt8} (hS : w.1 201 = .bytes S)
    (h203 : w.1 203 = .num (if modulusLength n < S.length then 1 else 0)) :
    execR Inverter.result w = pure (detOut Inverter.result w) ∧
      ((detOut Inverter.result w).1 rRes).toNat = resultVal n e y S T := by
  have hC := hG.consts
  suffices h : ∃ W, execR Inverter.result w = pure W ∧ (W.1 rRes).toNat = resultVal n e y S T by
    obtain ⟨W, h1, h2⟩ := h
    exact ⟨by rw [h1, detOut_eq h1], by rw [detOut_eq h1]; exact h2⟩
  simp only [Inverter.result, Inverter.invertByFactor, block, execR, List.map]
  mach_simp
  simp only [hC.hy, hC.h0, hC.hn, hC.he, hC.h1, hC.hK, hS, hG.tab1, toNat_num, toBytes_bytes]
  simp only [show n ≠ 0 from hn.ne', if_false, ite_false, ↓reduceIte]
  unfold resultVal extract
  by_cases hy0 : y = 0
  · simp [hy0]
  simp only [hy0, if_false, Val.num.injEq, ne_eq, not_false_eq_true, if_true]
  by_cases hg : Nat.gcd y n = 1
  swap
  · simp only [hg, if_false, if_true, not_false_eq_true]
    refine ⟨_, rfl, ?_⟩
    simp [Reduction.invertByFactor, Reduction.modInv, Nat.lcm]
  simp only [hg, if_true, not_true_eq_false, if_false]
  by_cases hlen : modulusLength n < S.length
  · simp [h203, hlen]
  simp only [h203, hlen, if_false, ite_false, ↓reduceIte, ite_true]
  have hmn : Nat.powMod (os2ip S) e n < n := by rw [Nat.powMod_def]; exact Nat.mod_lt _ hn
  have hf := findVal_idx (L := L) hG.small hmn
  simp only [bytesOf] at hf
  rw [hf]
  rcases hE : embeddedAt T (Nat.powMod (os2ip S) e n) with _ | x
  · simp
  have hx : x < n := by
    obtain ⟨X, h, y', hm⟩ := embeddedAt_mem hE
    exact (hG.small X h x y' hm).1
  have hox : os2ip (bytesOf n x) = x := (bytesOf_spec n hx).2
  simp only [bytesOf] at hox
  simp only [Option.elim_some, reduceCtorEq, if_false, ne_eq, not_false_eq_true, if_true, hox,
    not_true_eq_false, toBytes_bytes, ite_true, ite_false]
  by_cases hgx : Nat.gcd x n = 1
  · simp only [hgx, if_true]
    refine ⟨_, rfl, ?_⟩
    simp [Reduction.modInv]
  · simp only [hgx, if_false]
    refine ⟨_, rfl, ?_⟩
    simp [Reduction.invertByFactor, Reduction.modInv, Nat.lcm]

end RsaPss.Proofs.Mach
