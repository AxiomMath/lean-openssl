module

import all RsaPss.Proofs.Euf.Lists

open OracleSpec OracleComp

namespace RsaPss.Proofs.Euf

variable {L : ℕ} {σL σE : Type}

def ContRel (Inv : σL → ℕ → (List (Vector UInt8 L) → σE) → Prop) {α β : Type}
    (Gs : α → σE → ProbComp β) (F : α → σL → ProbComp β) : Prop :=
  ∀ a ls m es, Inv ls m es → (sampleBlocks L m >>= fun vs => Gs a (es vs)) =ᵈ F a ls

def Coupled (Inv : σL → ℕ → (List (Vector UInt8 L) → σE) → Prop) {α : Type}
    (x : StateT σE ProbComp α) (y : StateT σL ProbComp α) : Prop :=
  ∀ ls m es, Inv ls m es → ∀ {β : Type} (Gs : α → σE → ProbComp β) (F : α → σL → ProbComp β),
    ContRel Inv Gs F →
    (sampleBlocks L m >>= fun vs => (x.run (es vs)) >>= fun z => Gs z.1 z.2) =ᵈ
      (y.run ls >>= fun z => F z.1 z.2)

variable {Inv : σL → ℕ → (List (Vector UInt8 L) → σE) → Prop}

theorem Coupled.pure {α : Type} (a : α) : Coupled Inv (pure a) (pure a) := by
  intro ls m es hI β Gs F hGF
  simp only [StateT.run_pure, pure_bind]
  exact hGF a ls m es hI

theorem Coupled.bind {α γ : Type} {x : StateT σE ProbComp α} {y : StateT σL ProbComp α}
    {f : α → StateT σE ProbComp γ} {g : α → StateT σL ProbComp γ}
    (hxy : Coupled Inv x y) (hfg : ∀ a, Coupled Inv (f a) (g a)) :
    Coupled Inv (x >>= f) (y >>= g) := by
  intro ls m es hI β Gs F hGF
  simp only [StateT.run_bind, bind_assoc]
  exact hxy ls m es hI (fun a s => (f a).run s >>= fun w => Gs w.1 w.2)
    (fun a s => (g a).run s >>= fun w => F w.1 w.2)
    (fun a ls' m' es' hI' => hfg a ls' m' es' hI' Gs F hGF)

theorem Coupled.simulateQ {ι : Type} {spec : OracleSpec ι}
    {E : QueryImpl spec (StateT σE ProbComp)} {Lz : QueryImpl spec (StateT σL ProbComp)}
    (h : ∀ t, Coupled Inv (E t) (Lz t)) {α : Type} (oa : OracleComp spec α) :
    Coupled Inv (_root_.simulateQ E oa) (_root_.simulateQ Lz oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [simulateQ_pure] using Coupled.pure (Inv := Inv) a
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    exact (h t).bind ih

theorem Coupled.lift {α : Type} (p : ProbComp α) :
    Coupled Inv (liftM p : StateT σE ProbComp α) (liftM p) := by
  intro ls m es hI β Gs F hGF
  simp only [liftM, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_right _ fun a => hGF a ls m es hI

theorem Coupled.modify {fE : σE → σE} {fL : σL → σL}
    (h : ∀ ls m es, Inv ls m es → Inv (fL ls) m (fun vs => fE (es vs))) :
    Coupled Inv (modify fE : StateT σE ProbComp Unit) (modify fL) := by
  intro ls m es hI β Gs F hGF
  simp only [StateT.run_modify, pure_bind]
  exact hGF () (fL ls) m _ (h ls m es hI)

theorem Coupled.map_eq {α τ : Type} {x : StateT σE ProbComp α} {y : StateT σL ProbComp α}
    (hxy : Coupled Inv x y) (pE : σE → τ) (pL : σL → τ)
    (hp : ∀ ls m es, Inv ls m es → ∀ vs ∈ support (sampleBlocks L m), pE (es vs) = pL ls)
    {ls : σL} {m : ℕ} {es : List (Vector UInt8 L) → σE} (hI : Inv ls m es) :
    (sampleBlocks L m >>= fun vs => (fun z => (z.1, pE z.2)) <$> x.run (es vs)) =ᵈ
      (fun z => (z.1, pL z.2)) <$> y.run ls := by
  have h := hxy ls m es hI (fun a s => (Pure.pure (a, pE s) : ProbComp _))
    (fun a s => Pure.pure (a, pL s)) (by
      intro a ls' m' es' hI'
      refine (OracleComp.EvalDistEq.bind_congr_of_support _ (g := fun _ => Pure.pure (a, pL ls'))
        fun vs hvs => ?_).trans (OracleComp.EvalDistEq.bind_const _ _)
      show (Pure.pure (a, pE (es' vs)) : ProbComp _) =ᵈ _
      rw [hp ls' m' es' hI' vs hvs])
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using h

end RsaPss.Proofs.Euf
