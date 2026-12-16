module

import all RsaPss.Proofs.Euf.Games
import VCVio.OracleComp.EvalDist.Measure

open OracleSpec OracleComp

namespace RsaPss.Proofs.Euf

variable {L : ℕ}

theorem sampleBlocks_zero : sampleBlocks L 0 = pure [] := by
  simp [sampleBlocks]

theorem sampleBlocks_succ (k : ℕ) :
    sampleBlocks L (k + 1) = (($ᵗ Vector UInt8 L : ProbComp _) >>= fun v =>
      sampleBlocks L k >>= fun vs => pure (v :: vs)) := by
  simp only [sampleBlocks, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
  rfl

theorem length_of_mem_support_sampleBlocks {k : ℕ} {vs : List (Vector UInt8 L)}
    (h : vs ∈ support (sampleBlocks L k)) : vs.length = k := by
  induction k generalizing vs with
  | zero => simpa [sampleBlocks_zero] using h
  | succ k ih =>
    rw [sampleBlocks_succ] at h
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨v, -, ws, hws, rfl⟩ := h
    simp [ih hws]

theorem sampleBlocks_add (k m : ℕ) :
    sampleBlocks L (k + m) = (sampleBlocks L k >>= fun vs =>
      sampleBlocks L m >>= fun ws => pure (vs ++ ws)) := by
  induction k with
  | zero => simp [sampleBlocks_zero]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega, sampleBlocks_succ, sampleBlocks_succ, ih]
    simp [bind_assoc]

theorem sampleBlocks_extract {β : Type} :
    ∀ (i k : ℕ), i < k → ∀ (G : List (Vector UInt8 L) → ProbComp β),
      (sampleBlocks L k >>= G) =ᵈ
        (($ᵗ Vector UInt8 L : ProbComp _) >>= fun u => sampleBlocks L (k - 1) >>= fun ws =>
          G (ws.insertIdx i u)) := by
  intro i
  induction i with
  | zero =>
    intro k hk G
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [sampleBlocks_succ]
    simp only [bind_assoc, pure_bind, Nat.add_sub_cancel, List.insertIdx_zero]
    exact EvalDistEq.refl _
  | succ i ih =>
    intro k hk G
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [sampleBlocks_succ]
    simp only [bind_assoc, pure_bind, Nat.add_sub_cancel]
    refine (EvalDistEq.bind_right _ fun v => ih k (by omega) fun vs => G (v :: vs)).trans ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun u => ?_
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [sampleBlocks_succ]
    simp only [bind_assoc, pure_bind, Nat.add_sub_cancel, List.insertIdx_succ_cons]
    exact EvalDistEq.refl _

def filterMask : List Bool → List (Vector UInt8 L) → List (Vector UInt8 L)
  | [], _ => []
  | _, [] => []
  | true :: m, b :: bs => b :: filterMask m bs
  | false :: m, _ :: bs => filterMask m bs

def expandMask : List Bool → List (Vector UInt8 L) → List (Vector UInt8 L)
  | [], _ => []
  | true :: m, ws => ws.headD (Vector.replicate L 0) :: expandMask m ws.tail
  | false :: m, ws => Vector.replicate L 0 :: expandMask m ws

theorem sampleBlocks_mask {β : Type} :
    ∀ (m : List Bool) (G : List (Vector UInt8 L) → ProbComp β),
      (∀ bs, bs.length = m.length → G bs = G (expandMask m (filterMask m bs))) →
      (sampleBlocks L m.length >>= G) =ᵈ
        (sampleBlocks L (m.count true) >>= fun ws => G (expandMask m ws)) := by
  intro m
  induction m with
  | nil =>
    intro G hG
    simp only [List.length_nil, List.count_nil, sampleBlocks_zero, pure_bind, expandMask]
    exact EvalDistEq.refl _
  | cons b m ih =>
    intro G hG
    cases b with
    | true =>
      rw [List.length_cons, sampleBlocks_succ, List.count_cons_self, sampleBlocks_succ]
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun v => ?_
      refine (ih (fun bs => G (v :: bs)) fun bs hbs => ?_).trans ?_
      · rw [hG (v :: bs) (by simp [hbs])]; rfl
      · exact EvalDistEq.refl _
    | false =>
      rw [List.length_cons, sampleBlocks_succ, List.count_cons_of_ne (by decide)]
      simp only [bind_assoc, pure_bind]
      have hv : ∀ v bs, bs.length = m.length →
          G (v :: bs) = G (Vector.replicate L 0 :: bs) := by
        intro v bs hbs
        rw [hG (v :: bs) (by simp [hbs]), hG (Vector.replicate L 0 :: bs) (by simp [hbs])]
        rfl
      refine (OracleComp.EvalDistEq.bind_congr_of_support _ (g := fun _ =>
        sampleBlocks L m.length >>= fun bs => G (Vector.replicate L 0 :: bs)) fun v _ => ?_).trans ?_
      · exact OracleComp.EvalDistEq.bind_congr_of_support _ fun bs hbs =>
          by rw [hv v bs (length_of_mem_support_sampleBlocks hbs)]
      refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
      refine (ih (fun bs => G (Vector.replicate L 0 :: bs)) fun bs hbs => ?_).trans ?_
      · rw [hG (Vector.replicate L 0 :: bs) (by simp [hbs])]; rfl
      · exact EvalDistEq.refl _

end RsaPss.Proofs.Euf
