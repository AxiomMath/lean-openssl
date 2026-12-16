module

public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.EvalDist.Sum

public section

open OracleSpec OracleComp
open scoped ENNReal

namespace RsaPss.Proofs.Euf

variable {ι : Type} {spec : OracleSpec ι} {σ : Type}

abbrev WBound {α : Type} (w g : ι → ℕ) (oa : OracleComp spec α) (M G : ℕ) : Prop :=
  oa.IsQueryBound (M, G) (fun t b => w t ≤ b.1 ∧ g t ≤ b.2) (fun t b => (b.1 - w t, b.2 - g t))

theorem prEvent_flag_le (impl : QueryImpl spec (StateT σ ProbComp)) (flag : σ → Prop)
    (size : σ → ℕ) (w g : ι → ℕ) (S : ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ t s, ¬ flag s → size s + g t ≤ S →
      Pr{let z ← (impl t).run s}[flag z.2] ≤ w t * δ)
    (hsize : ∀ t s, ¬ flag s → ∀ z ∈ support ((impl t).run s), size z.2 ≤ size s + g t)
    {α : Type} (oa : OracleComp spec α) :
    ∀ (M G : ℕ), WBound w g oa M G → ∀ s, ¬ flag s → size s + G ≤ S →
      Pr{let z ← (simulateQ impl oa).run s}[flag z.2] ≤ M * δ := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro M G _ s hs _
    simp only [simulateQ_pure, StateT.run_pure]
    classical
    rw [prEvent_pure]; simp [hs]
  | query_bind t k ih =>
    intro M G hb s hs hS
    rw [WBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨⟨hw, hg⟩, hk⟩ := hb
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    have hM : (M : ℝ≥0∞) * δ = w t * δ + ((M - w t : ℕ) : ℝ≥0∞) * δ := by
      rw [← add_mul]; congr 1; exact_mod_cast (Nat.add_sub_cancel' hw).symm
    rw [hM]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => flag z.2) _ ?_).trans
      (add_le_add (hstep t s hs (by omega)) le_rfl)
    intro z hz hzf
    exact ih z.1 (M - w t) (G - g t) (hk z.1) z.2 hzf
      (by have := hsize t s hs z hz; omega)

end RsaPss.Proofs.Euf
