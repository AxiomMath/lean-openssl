module

import all RsaPss.Proofs.Euf.Tagged

open OracleSpec OracleComp OracleComp.ProgramLogic
open scoped ENNReal
open Spec.Modarith

namespace RsaPss.Proofs.Euf

open Reduction

variable {L : ℕ}

section RedRuns

variable (L n e yStar : ℕ) {T : Table L} {X : List UInt8} (t : ℕ)

theorem hashImpl_run_some {v : Vector UInt8 L} (h : lookup T X = some v) :
    (hashImpl L n e yStar X).run (T, t) = pure (v, (T, t)) := by
  simp [hashImpl, h]

theorem hashImpl_run_plain (h : lookup T X = none) (hM : isMPrime L X = false) :
    (hashImpl L n e yStar X).run (T, t) =
      ($ᵗ Vector UInt8 L : ProbComp _) >>= fun v => pure (v, (T ++ [(X, v, none)], t)) := by
  simp [hashImpl, h, hM]

noncomputable def embCont (T : Table L) (X : List UInt8) :
    Option (ℕ × ℕ) × ℕ → ProbComp (Vector UInt8 L × (Table L × ℕ))
  | (some (x, y), t) => program L n y (X.drop (L + 8)) >>= fun p =>
      pure (p.1, (T ++ [(X, p.1, some (x, y))] ++ mgfEntries p.2, t))
  | (none, t) => ($ᵗ Vector UInt8 L : ProbComp _) >>= fun v => pure (v, (T ++ [(X, v, none)], t))

theorem hashImpl_run_prog (h : lookup T X = none) (hM : isMPrime L X = true) :
    (hashImpl L n e yStar X).run (T, t) = sampleRep n e yStar t >>= embCont L n T X := by
  simp only [hashImpl, StateT.run_bind, StateT.run_get, pure_bind, h, hM, if_true]
  simp only [OracleComp.liftM_run_StateT, bind_assoc, pure_bind]
  refine bind_congr fun o => ?_
  rcases o with ⟨_ | ⟨x, y⟩, t'⟩
  · simp [embCont]
  · simp [embCont]

end RedRuns

variable (n e yStar : ℕ)

def TRel (s : St L) (T : Table L × ℕ) : Prop := TabRel n e yStar s T.1 ∧ Inv3 (mgfBlocks L n) s

def badF (s : St L) : Prop := s.bad = true

def noTries {L : ℕ} (T : Table L × ℕ) : Prop := T.2 = 0

variable {n e yStar}

theorem TabRel.of_eq {s s' : St L} {T : Table L} (h : TabRel n e yStar s T)
    (hc : s'.cache = s.cache) (hl : s'.log = s.log) : TabRel n e yStar s' T :=
  ⟨fun X => by rw [hc]; exact h.cache X, h.emb, fun X v hm hshape => by rw [hl]; exact h.signed X v hm hshape⟩

theorem inv3_with_bad {B : ℕ} {s : St L} (h : Inv3 B s) (b : Bool) : Inv3 B { s with bad := b } := h

theorem mem_support_program {L n y : ℕ} {salt : List UInt8}
    {o : Vector UInt8 L × List (List UInt8 × Vector UInt8 L)} (ho : o ∈ support (program L n y salt)) :
    ∃ u : List UInt8, o = programWith L n y salt u := by
  simp only [program, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
  obtain ⟨u, -, rfl⟩ := ho
  exact ⟨_, rfl⟩

theorem salt_length_of_isMPrime {X : List UInt8} (hM : isMPrime L X = true) :
    (X.drop (L + 8)).length = L := by
  simp only [isMPrime, Bool.and_eq_true, beq_iff_eq] at hM
  simp [hM.1]; omega

theorem length_of_isMPrime {X : List UInt8} (hM : isMPrime L X = true) : X.length = 2 * L + 8 := by
  simp only [isMPrime, Bool.and_eq_true, beq_iff_eq] at hM
  exact hM.1

theorem ale_bind_pure {γ α β : Type} (mz : ProbComp γ) (p₁ : γ → α) (p₂ : γ → β)
    {Rel : α → β → Prop} (h : ∀ z ∈ support mz, Rel (p₁ z) (p₂ z)) :
    ALe (mz >>= fun z => pure (p₁ z)) (mz >>= fun z => pure (p₂ z)) Rel 0 :=
  ALe.of_coupling' mz p₁ p₂ (by rw [map_eq_bind_pure_comp]; exact EvalDistEq.refl _)
    (by rw [map_eq_bind_pure_comp]; exact EvalDistEq.refl _) h

section Hash

variable (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) (hsize : bits n ≤ 16384)
  (hn : 0 < n) (hinj : RepOk n e yStar)

include hL hbits hsize hn hinj in
theorem ale_hash (X : List UInt8) (s : St L) (T : Table L × ℕ) (hR : TRel n e yStar s T) :
    ALe ((hashEager (mgfBlocks L n) X).run s) ((hashImpl L n e yStar X).run T)
      (RelE noTries badF (TRel n e yStar)) 0 := by
  classical
  obtain ⟨T, t⟩ := T
  obtain ⟨hT, hI⟩ := hR
  cases hX : s.cache X with
  | some v =>
    have hX' : lookup T X = some v := (hT.cache X).symm.trans hX
    rw [hashEager_run_some _ hX, hashImpl_run_some L n e yStar t hX']
    exact ALe.pure (Rel := RelE noTries badF (TRel n e yStar)) (Or.inr (Or.inr ⟨rfl, hT, hI⟩))
  | none =>
    have hX' : lookup T X = none := (hT.cache X).symm.trans hX
    cases hM : isMPrime L X with
    | false =>
      rw [hashEager_run_plain _ hX hM, hashImpl_run_plain L n e yStar t hX' hM]
      exact ale_bind_pure ($ᵗ Vector UInt8 L) (fun v => (v, s.put X v))
        (fun v => (v, (T ++ [(X, v, none)], t))) (Rel := RelE noTries badF (TRel n e yStar))
        fun v _ => Or.inr (Or.inr ⟨rfl, hT.put_adv hM v, inv3_plain _ hI hM v⟩)
    | true =>
      rw [hashEager_run_prog _ hX hM, hashImpl_run_prog L n e yStar t hX' hM]
      change ALe _ _ (fun a b => noTries b.2 ∨ RelB badF (TRel n e yStar) a b) 0
      have hsalt := salt_length_of_isMPrime hM
      have h := ale_prog (n := n) e yStar hn hL hbits hsalt hinj
        (fun _ o => (pure (o.1, { ((s.put X o.1).putAll o.2) with
          bad := s.bad || decide (s.seedHit o.1) }) : ProbComp _))
        (embCont L n T X)
        (fun x y t' p => pure (p.1, (T ++ [(X, p.1, some (x, y))] ++ mgfEntries p.2, t')))
        (fun x y t' => rfl) (fun b => noTries b.2)
        (fun b hb => by
          simp only [embCont, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
          obtain ⟨v, -, rfl⟩ := hb
          rfl)
        (RelB badF (TRel n e yStar)) 0 t
        (fun x hx t' o ho => by
          refine ALe.pure (Or.inr ?_)
          by_cases hs : s.seedHit o.1
          · left; simp [badF, hs]
          · right
            obtain ⟨u, rfl⟩ := mem_support_program ho
            refine ⟨rfl, ?_, ?_⟩
            · have := hT.prog hL hsize (length_of_isMPrime hM) (repOf n e yStar x.val)
                (X.drop (L + 8)) u hs (some (x.val, repOf n e yStar x.val))
                (fun x' y' h => by
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨rfl, rfl, by omega, hx, rfl⟩)
                s.log (List.prefix_refl _) (by simp)
              exact this.of_eq rfl (by simp [putAll_log, put_log])
            · refine inv3_with_bad ?_ _
              rw [programWith_eq_blockEntries]
              exact inv3_prog _ hI hX _ (length_programWith_blocks L n _ _ _))
      simpa using h

end Hash

end RsaPss.Proofs.Euf
