module

public import VCVio.ProgramLogic.Unary.HoareTriple
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.StateT.Basic

@[expose] public section

open OracleSpec OracleComp OracleComp.ProgramLogic
open scoped ENNReal

namespace RsaPss.Proofs.Euf

def ALe {α β : Type} (mx : ProbComp α) (my : ProbComp β) (Rel : α → β → Prop) (ε : ℝ≥0∞) :
    Prop :=
  ∀ g₁ : α → ℝ≥0∞, ∀ g₂ : β → ℝ≥0∞, (∀ a, g₁ a ≤ 1) → (∀ a b, Rel a b → g₁ a ≤ g₂ b) →
    wp mx g₁ ≤ wp my g₂ + ε

theorem wp_congr_of_evalDistEq {α : Type} {mx my : ProbComp α} (h : mx =ᵈ my) (g : α → ℝ≥0∞) :
    wp mx g = wp my g :=
  letI : MeasurableSpace α := ⊤
  wp_congr_evalDist h.evalDist_eq g Measurable.of_discrete

theorem wp_le_one_of_le {α : Type} (mx : ProbComp α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    wp mx g ≤ 1 :=
  wp_le_const_of_support mx fun a _ => hg a

namespace ALe

variable {α β γ δ : Type} {mx : ProbComp α} {my : ProbComp β} {Rel Rel' : α → β → Prop}
  {ε ε' : ℝ≥0∞}

theorem mono (h : ALe mx my Rel ε) (hR : ∀ a b, Rel a b → Rel' a b) (hε : ε ≤ ε') :
    ALe mx my Rel' ε' :=
  fun g₁ g₂ h1 h12 => (h g₁ g₂ h1 fun a b hab => h12 a b (hR a b hab)).trans (add_le_add le_rfl hε)

theorem one (mx : ProbComp α) (my : ProbComp β) (Rel : α → β → Prop) : ALe mx my Rel 1 :=
  fun _ _ h1 _ => (wp_le_one_of_le mx h1).trans le_add_self

theorem congr_left {mx' : ProbComp α} (h : ALe mx my Rel ε) (hx : mx' =ᵈ mx) :
    ALe mx' my Rel ε := fun g₁ g₂ h1 h12 => by
  rw [wp_congr_of_evalDistEq hx]; exact h g₁ g₂ h1 h12

theorem congr_right {my' : ProbComp β} (h : ALe mx my Rel ε) (hy : my' =ᵈ my) :
    ALe mx my' Rel ε := fun g₁ g₂ h1 h12 => by
  rw [wp_congr_of_evalDistEq hy]; exact h g₁ g₂ h1 h12

theorem of_le_one
    (h : ∀ g₁ : α → ℝ≥0∞, ∀ g₂ : β → ℝ≥0∞, (∀ a, g₁ a ≤ 1) → (∀ b, g₂ b ≤ 1) →
      (∀ a b, Rel a b → g₁ a ≤ g₂ b) → wp mx g₁ ≤ wp my g₂ + ε) :
    ALe mx my Rel ε := by
  intro g₁ g₂ h1 h12
  refine (h g₁ (fun b => min (g₂ b) 1) h1 (fun b => min_le_right _ _)
    fun a b hab => le_min (h12 a b hab) (h1 a)).trans ?_
  gcongr with b
  exact min_le_left _ _

theorem of_coupling (mz : ProbComp γ) (p₁ : γ → α) (p₂ : γ → β) (E : γ → Prop)
    (h₁ : mx =ᵈ p₁ <$> mz) (h₂ : my =ᵈ p₂ <$> mz)
    (hR : ∀ z ∈ support mz, ¬ E z → Rel (p₁ z) (p₂ z)) :
    ALe mx my Rel (Pr{let z ← mz}[E z]) := by
  classical
  intro g₁ g₂ h1 h12
  rw [wp_congr_of_evalDistEq h₁, wp_congr_of_evalDistEq h₂, wp_map, wp_map,
    prEvent_eq_wp_indicator, ← wp_add]
  refine wp_mono_of_support mz fun z hz => ?_
  simp only [Function.comp_apply]
  by_cases hE : E z
  · simp only [hE, if_true]; exact (h1 _).trans le_add_self
  · simp only [hE, if_false, add_zero]; exact h12 _ _ (hR z hz hE)

theorem of_coupling' (mz : ProbComp γ) (p₁ : γ → α) (p₂ : γ → β)
    (h₁ : mx =ᵈ p₁ <$> mz) (h₂ : my =ᵈ p₂ <$> mz)
    (hR : ∀ z ∈ support mz, Rel (p₁ z) (p₂ z)) : ALe mx my Rel 0 := by
  have := of_coupling mz p₁ p₂ (fun _ => False) h₁ h₂ fun z hz _ => hR z hz
  simpa using this

theorem pure {a : α} {b : β} (h : Rel a b) : ALe (pure a : ProbComp α) (pure b) Rel 0 :=
  fun g₁ g₂ _ h12 => by simp only [wp_pure, add_zero]; exact h12 a b h

theorem bind {f : α → ProbComp γ} {g : β → ProbComp δ} {R₀ : α → β → Prop} {R : γ → δ → Prop}
    {ε₁ : β → ℝ≥0∞} (h₀ : ALe mx my R₀ ε)
    (h₁ : ∀ a ∈ support mx, ∀ b ∈ support my, R₀ a b → ALe (f a) (g b) R (ε₁ b)) :
    ALe (mx >>= f) (my >>= g) R (ε + wp my ε₁) := by
  classical
  intro g₁ g₂ h1 h12
  rw [wp_bind, wp_bind]
  set H₁ : α → ℝ≥0∞ := fun a => if a ∈ support mx then wp (f a) g₁ else 0
  set H₂ : β → ℝ≥0∞ := fun b => if b ∈ support my then wp (g b) g₂ + ε₁ b else ⊤
  have e1 : wp mx (fun a => wp (f a) g₁) = wp mx H₁ :=
    wp_congr_of_support mx fun a ha => by simp only [H₁, if_pos ha]
  have e2 : wp my (fun b => wp (g b) g₂ + ε₁ b) = wp my H₂ :=
    wp_congr_of_support my fun b hb => by simp only [H₂, if_pos hb]
  have key : wp mx H₁ ≤ wp my H₂ + ε := by
    refine h₀ H₁ H₂ (fun a => ?_) fun a b hab => ?_
    · simp only [H₁]; split
      · exact wp_le_one_of_le _ h1
      · exact zero_le_one
    · simp only [H₁, H₂]
      split
      · split
        · exact h₁ a ‹_› b ‹_› hab g₁ g₂ h1 h12
        · exact le_top
      · exact zero_le
  rw [e1]
  refine key.trans (le_of_eq ?_)
  rw [← e2, wp_add]
  ring

theorem bind_const {f : α → ProbComp γ} {g : β → ProbComp δ} {R₀ : α → β → Prop}
    {R : γ → δ → Prop} (h₀ : ALe mx my R₀ ε)
    (h₁ : ∀ a ∈ support mx, ∀ b ∈ support my, R₀ a b → ALe (f a) (g b) R ε') :
    ALe (mx >>= f) (my >>= g) R (ε + ε') := by
  have := bind (ε₁ := fun _ => ε') h₀ h₁
  rwa [wp_const] at this

theorem of_left (h : ∀ a ∈ support mx, ∀ b, Rel a b) : ALe mx my Rel 0 := by
  intro g₁ g₂ _ h12
  have hc : wp mx g₁ ≤ ⨅ b, g₂ b :=
    wp_le_const_of_support mx fun a ha => le_iInf fun b => h12 a b (h a ha b)
  refine hc.trans ?_
  rw [add_zero, ← wp_const my (⨅ b, g₂ b)]
  exact wp_mono my fun b => iInf_le _ b

theorem of_right (h : ∀ b ∈ support my, ∀ a, Rel a b) : ALe mx my Rel 0 := by
  intro g₁ g₂ _ h12
  rw [add_zero]
  calc wp mx g₁ ≤ ⨆ a, g₁ a := wp_le_const_of_support mx fun a _ => le_iSup g₁ a
    _ = wp my (fun _ => ⨆ a, g₁ a) := (wp_const my _).symm
    _ ≤ wp my g₂ := wp_mono_of_support my fun b hb => iSup_le fun a => h12 a b (h b hb a)

theorem of_support (h : ∀ a ∈ support mx, ∀ b ∈ support my, Rel a b) : ALe mx my Rel 0 := by
  classical
  intro g₁ g₂ _ h12
  set c : ℝ≥0∞ := ⨅ b ∈ support my, g₂ b
  have hc : wp mx g₁ ≤ c :=
    wp_le_const_of_support mx fun a ha => le_iInf₂ fun b hb => h12 a b (h a ha b hb)
  refine hc.trans ?_
  rw [add_zero, ← wp_const my c]
  exact wp_mono_of_support my fun b hb => iInf₂_le b hb

theorem slack (E : α → Prop) (h : ALe mx my (fun a b => E a ∨ Rel a b) ε) :
    ALe mx my Rel (ε + Pr{let a ← mx}[E a]) := by
  classical
  intro g₁ g₂ h1 h12
  have hsplit : wp mx g₁ ≤ wp mx (fun a => if E a then 0 else g₁ a) + Pr{let a ← mx}[E a] := by
    rw [prEvent_eq_wp_indicator, ← wp_add]
    refine wp_mono mx fun a => ?_
    by_cases hE : E a
    · simp only [hE, if_true, zero_add]; exact h1 a
    · simp [hE]
  refine hsplit.trans ?_
  have := h (fun a => if E a then 0 else g₁ a) g₂ (fun a => by split <;> simp [h1 a])
    fun a b hab => by
      by_cases hE : E a
      · simp [hE]
      · simp only [hE, if_false]
        exact h12 a b (hab.resolve_left hE)
  calc _ ≤ wp my g₂ + ε + Pr{let a ← mx}[E a] := by gcongr
    _ = _ := by ring

theorem map {f₁ : α → γ} {f₂ : β → δ} {R : γ → δ → Prop} (h : ALe mx my Rel ε)
    (hR : ∀ a b, Rel a b → R (f₁ a) (f₂ b)) : ALe (f₁ <$> mx) (f₂ <$> my) R ε := by
  intro g₁ g₂ h1 h12
  rw [wp_map, wp_map]
  exact h _ _ (fun a => h1 _) fun a b hab => h12 _ _ (hR a b hab)

theorem prEvent_le (h : ALe mx my Rel ε) (E₁ : α → Prop) (E₂ : β → Prop)
    (hE : ∀ a b, Rel a b → E₁ a → E₂ b) :
    Pr{let a ← mx}[E₁ a] ≤ Pr{let b ← my}[E₂ b] + ε := by
  classical
  rw [prEvent_eq_wp_indicator, prEvent_eq_wp_indicator]
  refine h _ _ (fun a => by split <;> simp) fun a b hab => ?_
  by_cases h₁ : E₁ a
  · simp [h₁, hE a b hab h₁]
  · simp [h₁]

end ALe

section Sim

variable {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ : Type}

abbrev EBound {α : Type} (ε : ι → ℝ≥0∞) (g : ι → ℕ) (oa : OracleComp spec α) (E : ℝ≥0∞)
    (G : ℕ) : Prop :=
  oa.IsQueryBound (E, G) (fun t b => ε t ≤ b.1 ∧ g t ≤ b.2) (fun t b => (b.1 - ε t, b.2 - g t))

def RelB (bad : σ₁ → Prop) (R : σ₁ → σ₂ → Prop) {α : Type} (a : α × σ₁) (b : α × σ₂) : Prop :=
  bad a.2 ∨ (a.1 = b.1 ∧ R a.2 b.2)

def RelE (esc : σ₂ → Prop) (bad : σ₁ → Prop) (R : σ₁ → σ₂ → Prop) {α : Type} (a : α × σ₁)
    (b : α × σ₂) : Prop :=
  esc b.2 ∨ RelB bad R a b

theorem ALe.sim (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp)) (esc : σ₂ → Prop) (bad : σ₁ → Prop)
    (R : σ₁ → σ₂ → Prop) (size : σ₁ → ℕ) (ε : ι → ℝ≥0∞) (g : ι → ℕ) (S : ℕ)
    (hstep : ∀ t s₁ s₂, ¬ bad s₁ → R s₁ s₂ → size s₁ + g t ≤ S →
      ALe ((impl₁ t).run s₁) ((impl₂ t).run s₂) (RelE esc bad R) (ε t))
    (hsize : ∀ t s₁ s₂, ¬ bad s₁ → R s₁ s₂ → ∀ z ∈ support ((impl₁ t).run s₁),
      size z.2 ≤ size s₁ + g t)
    (hmono : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (hesc : ∀ t s, esc s → ∀ z ∈ support ((impl₂ t).run s), esc z.2)
    {α : Type} (oa : OracleComp spec α) :
    ∀ (E : ℝ≥0∞) (G : ℕ), EBound ε g oa E G → ∀ s₁ s₂, ¬ bad s₁ → R s₁ s₂ → size s₁ + G ≤ S →
      ALe ((simulateQ impl₁ oa).run s₁) ((simulateQ impl₂ oa).run s₂) (RelE esc bad R) E := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro E G _ s₁ s₂ _ hR _
    simp only [simulateQ_pure, StateT.run_pure]
    exact (ALe.pure (Rel := RelE esc bad R) (Or.inr (Or.inr ⟨rfl, hR⟩))).mono (fun _ _ h => h)
      zero_le
  | query_bind t k ih =>
    intro E G hb s₁ s₂ hs hR hS
    rw [EBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨⟨hε, hg⟩, hk⟩ := hb
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    have h := ALe.bind_const (ε' := E - ε t)
      (f := fun z => (simulateQ impl₁ (k z.1)).run z.2)
      (g := fun w => (simulateQ impl₂ (k w.1)).run w.2) (R := RelE esc bad R)
      (hstep t s₁ s₂ hs hR (by omega)) fun z hz w _ hzw => by
        by_cases hzb : bad z.2
        · refine (ALe.of_left fun z' hz' _ => Or.inr (Or.inl ?_)).mono (fun _ _ h => h) zero_le
          exact Relational.forall_mem_support_simulateQ_run_of_bad impl₁ bad hmono _ hzb z' hz'
        · rcases hzw with hzw | hzw | ⟨h1, h2⟩
          · refine (ALe.of_right fun w' hw' _ => Or.inl ?_).mono (fun _ _ h => h) zero_le
            exact Relational.forall_mem_support_simulateQ_run_of_bad impl₂ esc hesc _ hzw w' hw'
          · exact absurd hzw hzb
          · rw [← h1]
            exact ih z.1 (E - ε t) (G - g t) (hk z.1) z.2 w.2 hzb h2
              (by have := hsize t s₁ s₂ hs hR z hz; omega)
    rwa [add_tsub_cancel_of_le hε] at h

end Sim

end RsaPss.Proofs.Euf
