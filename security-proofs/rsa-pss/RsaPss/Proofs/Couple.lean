module

public import Machine
public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.SimSemantics.StateT.Basic

@[expose] public section

open OracleSpec OracleComp

namespace Machine.Couple

variable {α β γ δ : Type}

theorem evalDistEq_bind_of_support (mx : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ a ∈ support mx, f a =ᵈ g a) : mx >>= f =ᵈ mx >>= g := by
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  show prEvent (p <$> (mx >>= f)) = prEvent (p <$> (mx >>= g))
  simp only [map_bind]
  unfold prEvent
  rw [evalDist_bind_congr_of_support mx (fun a => p <$> f a) (fun a => p <$> g a)
    (fun a ha => ((h a ha).map p).evalDist_eq)]

theorem map_of_support {mx : ProbComp α} {f g : α → β}
    (h : ∀ a ∈ support mx, f a = g a) : f <$> mx =ᵈ g <$> mx := by
  simp only [map_eq_bind_pure_comp]
  exact evalDistEq_bind_of_support mx fun a ha => by simp [h a ha]

end Machine.Couple

namespace Machine

open Couple

def Coupled {α β : Type} (mx : ProbComp α) (my : ProbComp β) (R : α → β → Prop) : Prop :=
  ∃ m : ProbComp (α × β), Prod.fst <$> m =ᵈ mx ∧ Prod.snd <$> m =ᵈ my ∧
    ∀ p ∈ support m, R p.1 p.2

namespace Coupled

variable {α β γ δ : Type} {mx : ProbComp α} {my : ProbComp β} {R S : α → β → Prop}

theorem pure' {a : α} {b : β} (h : R a b) : Coupled (pure a) (pure b) R :=
  ⟨pure (a, b), by simp, by simp, by simp [h]⟩

theorem mono (h : Coupled mx my R) (hR : ∀ a b, R a b → S a b) : Coupled mx my S := by
  obtain ⟨m, h1, h2, h3⟩ := h
  exact ⟨m, h1, h2, fun p hp => hR _ _ (h3 p hp)⟩

theorem of_left {mx' : ProbComp α} (he : mx =ᵈ mx') (h : Coupled mx' my R) : Coupled mx my R := by
  obtain ⟨m, h1, h2, h3⟩ := h
  exact ⟨m, h1.trans he.symm, h2, h3⟩

theorem of_right {my' : ProbComp β} (he : my =ᵈ my') (h : Coupled mx my' R) :
    Coupled mx my R := by
  obtain ⟨m, h1, h2, h3⟩ := h
  exact ⟨m, h1, h2.trans he.symm, h3⟩

theorem bind {f : α → ProbComp γ} {g : β → ProbComp δ} {S : γ → δ → Prop}
    (h : Coupled mx my R) (hk : ∀ a b, R a b → Coupled (f a) (g b) S) :
    Coupled (mx >>= f) (my >>= g) S := by
  classical
  obtain ⟨m, h1, h2, h3⟩ := h
  let K : α × β → ProbComp (γ × δ) := fun p =>
    if hp : R p.1 p.2 then Classical.choose (hk p.1 p.2 hp)
    else (do let x ← f p.1; let y ← g p.2; pure (x, y))
  have hK : ∀ p ∈ support m, Prod.fst <$> K p =ᵈ f p.1 ∧ Prod.snd <$> K p =ᵈ g p.2 ∧
      ∀ q ∈ support (K p), S q.1 q.2 := fun p hp => by
    have hR := h3 p hp
    simp only [K, dif_pos hR]
    exact Classical.choose_spec (hk p.1 p.2 hR)
  refine ⟨m >>= K, ?_, ?_, ?_⟩
  · rw [map_bind]
    refine (evalDistEq_bind_of_support m fun p hp => (hK p hp).1).trans ?_
    rw [show (m >>= fun p => f p.1) = (Prod.fst <$> m) >>= f by rw [bind_map_left]]
    exact h1.bind_left f
  · rw [map_bind]
    refine (evalDistEq_bind_of_support m fun p hp => (hK p hp).2.1).trans ?_
    rw [show (m >>= fun p => g p.2) = (Prod.snd <$> m) >>= g by rw [bind_map_left]]
    exact h2.bind_left g
  · intro q hq
    rw [mem_support_bind_iff] at hq
    obtain ⟨p, hp, hq⟩ := hq
    exact (hK p hp).2.2 q hq

theorem map_left {f : α → γ} {T : γ → β → Prop} (h : Coupled mx my R)
    (hR : ∀ a b, R a b → T (f a) b) : Coupled (f <$> mx) my T := by
  obtain ⟨m, h1, h2, h3⟩ := h
  refine ⟨Prod.map f id <$> m, ?_, ?_, ?_⟩
  · rw [Functor.map_map]
    exact (show (fun p => (Prod.map f id p).1) <$> m = f <$> (Prod.fst <$> m) by
      rw [Functor.map_map]; rfl) ▸ h1.map f
  · rw [Functor.map_map]; exact h2
  · intro q hq
    rw [support_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact hR _ _ (h3 p hp)

theorem map_right {f : β → γ} {T : α → γ → Prop} (h : Coupled mx my R)
    (hR : ∀ a b, R a b → T a (f b)) : Coupled mx (f <$> my) T := by
  obtain ⟨m, h1, h2, h3⟩ := h
  refine ⟨Prod.map id f <$> m, ?_, ?_, ?_⟩
  · rw [Functor.map_map]; exact h1
  · rw [Functor.map_map]
    exact (show (fun p => (Prod.map id f p).2) <$> m = f <$> (Prod.snd <$> m) by
      rw [Functor.map_map]; rfl) ▸ h2.map f
  · intro q hq
    rw [support_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact hR _ _ (h3 p hp)

theorem map_map {mx : ProbComp α} {f : α → β} {g : α → γ} {T : β → γ → Prop}
    (h : ∀ a, T (f a) (g a)) : Coupled (f <$> mx) (g <$> mx) T :=
  ⟨(fun a => (f a, g a)) <$> mx, by simp [Functor.map_map], by simp [Functor.map_map], by
    intro p hp; rw [support_map] at hp; obtain ⟨a, _, rfl⟩ := hp; exact h a⟩

theorem refl (mx : ProbComp α) : Coupled mx mx (· = ·) :=
  ⟨(fun a => (a, a)) <$> mx, by simp, by simp, by simp⟩

theorem dist {F : α → γ} {G : β → γ} (h : Coupled mx my R) (hR : ∀ a b, R a b → F a = G b) :
    F <$> mx =ᵈ G <$> my := by
  obtain ⟨m, h1, h2, h3⟩ := h
  refine (h1.symm.map F).trans ?_
  refine EvalDistEq.trans ?_ (h2.map G)
  rw [Functor.map_map, Functor.map_map]
  exact map_of_support fun p hp => hR _ _ (h3 p hp)

theorem exists_right (h : Coupled mx my R) : ∀ a ∈ support mx, ∃ b ∈ support my, R a b := by
  obtain ⟨m, h1, h2, h3⟩ := h
  intro a ha
  rw [← support_eq_of_evalDistEq h1, support_map] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  refine ⟨p.2, ?_, h3 p hp⟩
  rw [← support_eq_of_evalDistEq h2, support_map]
  exact ⟨p, hp, rfl⟩

end Coupled

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ τ : Type}

theorem coupled_simulateQ₂ (impl' : QueryImpl spec (OracleComp spec'))
    (ans : QueryImpl spec' (StateT σ ProbComp)) (impl₂ : QueryImpl spec (StateT τ ProbComp))
    (Inv : σ → τ → Prop)
    (h : ∀ q s t, Inv s t → Coupled ((simulateQ ans (impl' q)).run s) ((impl₂ q).run t)
      (fun a b => a.1 = b.1 ∧ Inv a.2 b.2)) :
    ∀ {α : Type} (oa : OracleComp spec α) (s : σ) (t : τ), Inv s t →
      Coupled ((simulateQ ans (simulateQ impl' oa)).run s) ((simulateQ impl₂ oa).run t)
        (fun a b => a.1 = b.1 ∧ Inv a.2 b.2) := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s t hst
    simpa using Coupled.pure' (R := fun (a : α × σ) (b : α × τ) => a.1 = b.1 ∧ Inv a.2 b.2)
      (a := (a, s)) (b := (a, t)) ⟨rfl, hst⟩
  | query_bind q k ih =>
    intro s t hst
    simp only [simulateQ_query_bind]
    simp only [simulateQ_bind, StateT.run_bind, OracleComp.liftM_run_StateT]
    refine (h q s t hst).bind fun a b hab => ?_
    obtain ⟨e, hi⟩ := hab
    rw [e]
    exact ih _ a.2 b.2 hi

end Machine
