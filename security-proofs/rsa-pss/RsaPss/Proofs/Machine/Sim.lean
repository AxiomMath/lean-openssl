module

public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.SimSemantics.StateT.Basic

@[expose] public section

open OracleSpec OracleComp

namespace RsaPss.Proofs.Mach

theorem evalDistEq_bind_of_support {α β : Type} (mx : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ a ∈ support mx, f a =ᵈ g a) : mx >>= f =ᵈ mx >>= g := by
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  show prEvent (p <$> (mx >>= f)) = prEvent (p <$> (mx >>= g))
  simp only [map_bind]
  unfold prEvent
  rw [evalDist_bind_congr_of_support mx (fun a => p <$> f a) (fun a => p <$> g a)
    (fun a ha => ((h a ha).map p).evalDist_eq)]

theorem evalDistEq_of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : mx =ᵈ my := h ▸ .rfl

theorem bind_proj {α β γ : Type} {mx : ProbComp α} {my : ProbComp γ} {K : α → ProbComp β}
    {G : γ → ProbComp β} (proj : α → γ) (hproj : proj <$> mx =ᵈ my)
    (hK : ∀ a ∈ support mx, proj a ∈ support my → K a =ᵈ G (proj a)) : mx >>= K =ᵈ my >>= G := by
  have hs : ∀ a ∈ support mx, proj a ∈ support my := fun a ha => by
    rw [← support_eq_of_evalDistEq hproj, support_map]; exact ⟨a, ha, rfl⟩
  refine (evalDistEq_bind_of_support mx fun a ha => hK a ha (hs a ha)).trans ?_
  rw [← bind_map_left]
  exact hproj.bind_left G

theorem map_of_support {α β : Type} {mx : ProbComp α} {f g : α → β}
    (h : ∀ a ∈ support mx, f a = g a) : f <$> mx =ᵈ g <$> mx := by
  simp only [map_eq_bind_pure_comp]
  exact evalDistEq_bind_of_support mx fun a ha => by simp [h a ha]

variable {ι : Type} {spec : OracleSpec ι} {σ τ : Type}

theorem simulateQ_inv (impl : QueryImpl spec (StateT τ ProbComp)) (I : τ → Prop)
    (hI : ∀ q t, I t → ∀ p ∈ support ((impl q).run t), I p.2) :
    ∀ {α : Type} (oa : OracleComp spec α) (t : τ), I t →
      ∀ p ∈ support ((simulateQ impl oa).run t), I p.2 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro t h p hp; simp at hp; subst hp; exact h
  | query_bind q k ih =>
    intro t h p hp
    simp only [simulateQ_query_bind, StateT.run_bind, OracleComp.liftM_run_StateT, support_bind,
      Set.mem_iUnion, exists_prop] at hp
    obtain ⟨p', hp', hp⟩ := hp
    exact ih p'.1 p'.2 (hI q t h p' hp') p hp

theorem simulateQ_proj {κ : Type} (impl₁ : QueryImpl spec (StateT σ ProbComp))
    (impl₂ : QueryImpl spec (StateT τ ProbComp)) (α₁ : σ → Option κ) (α₂ : τ → κ) (I : τ → Prop)
    (hI : ∀ q t, I t → ∀ p ∈ support ((impl₂ q).run t), I p.2)
    (hstep : ∀ q s t, I t → α₁ s = some (α₂ t) →
      Prod.map id α₁ <$> (impl₁ q).run s =ᵈ Prod.map id (some ∘ α₂) <$> (impl₂ q).run t) :
    ∀ {α : Type} (oa : OracleComp spec α) (s : σ) (t : τ), I t → α₁ s = some (α₂ t) →
      Prod.map id α₁ <$> (simulateQ impl₁ oa).run s =ᵈ
        Prod.map id (some ∘ α₂) <$> (simulateQ impl₂ oa).run t := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro s t _ h; simp [h]
  | query_bind q k ih =>
    intro s t hIt h
    simp only [simulateQ_query_bind, StateT.run_bind, map_bind, OracleComp.liftM_run_StateT]
    have hs := support_eq_of_evalDistEq (hstep q s t hIt h)
    classical
    let pick : Option κ → σ := fun o => if hx : ∃ s', α₁ s' = o then Classical.choose hx else s
    have hpick : ∀ o, (∃ s', α₁ s' = o) → α₁ (pick o) = o := fun o hx => by
      simp only [pick, dite_eq_left_iff, hx, dite_true]; exact Classical.choose_spec hx
    let F : spec.Range q × Option κ → ProbComp (α × Option κ) := fun p =>
      Prod.map id α₁ <$> (simulateQ impl₁ (k p.1)).run (pick p.2)
    have h1 : ((impl₁ q).run s >>= fun p => Prod.map id α₁ <$> (simulateQ impl₁ (k p.1)).run p.2) =ᵈ
        (Prod.map id α₁ <$> (impl₁ q).run s) >>= F := by
      rw [bind_map_left]
      refine evalDistEq_bind_of_support _ fun p hp => ?_
      have hm : (p.1, α₁ p.2) ∈ support (Prod.map id (some ∘ α₂) <$> (impl₂ q).run t) := by
        rw [← hs, support_map]; exact ⟨p, hp, rfl⟩
      rw [support_map] at hm
      obtain ⟨p', hp', hpp⟩ := hm
      simp only [Prod.map, id, Function.comp, Prod.mk.injEq] at hpp
      obtain ⟨h1', h2'⟩ := hpp
      have hI' := hI q t hIt p' hp'
      have hk := hpick (α₁ p.2) ⟨p.2, rfl⟩
      simp only [Prod.map, id, F]
      rw [← h1']
      exact (ih p'.1 p.2 p'.2 hI' h2'.symm).trans (ih p'.1 _ p'.2 hI' (hk.trans h2'.symm)).symm
    have h2 : ((impl₂ q).run t >>= fun p =>
        Prod.map id (some ∘ α₂) <$> (simulateQ impl₂ (k p.1)).run p.2) =ᵈ
        (Prod.map id (some ∘ α₂) <$> (impl₂ q).run t) >>= F := by
      rw [bind_map_left]
      refine evalDistEq_bind_of_support _ fun p hp => ?_
      have hm : (p.1, some (α₂ p.2)) ∈ support (Prod.map id α₁ <$> (impl₁ q).run s) := by
        rw [hs, support_map]; exact ⟨p, hp, rfl⟩
      rw [support_map] at hm
      obtain ⟨p'', -, hpp⟩ := hm
      simp only [Prod.map, id, Prod.mk.injEq] at hpp
      have hk := hpick (some (α₂ p.2)) ⟨p''.2, hpp.2⟩
      exact (ih p.1 _ p.2 (hI q t hIt p hp) hk).symm
    exact h1.trans (((hstep q s t hIt h).bind_left F).trans h2.symm)

end RsaPss.Proofs.Mach
