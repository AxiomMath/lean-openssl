module

import all RsaPss.Proofs.Euf.Games
import all RsaPss.Proofs.Natural
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.CryptoFoundations.SignatureAlg
import ToMathlib.Control.WriterT

open OracleSpec OracleComp

namespace RsaPss.Proofs.Euf

open Reduction

variable {L : ℕ}

def hq (x : List UInt8) : OracleComp (hashSpec L) (Vector UInt8 L) :=
  liftM ((hashSpec L).query x)

theorem pssSignWith_eq_simulateQ {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : QueryImpl (hashSpec L) m) (sk : SecretKey) (salt M : List UInt8) :
    pssSignWith (fun x => H x) sk salt M = simulateQ H (pssSignWith hq sk salt M) := by
  rw [pssSignWith_natural (fun x => simulateQ H x) (fun a => simulateQ_pure _ a)
    (fun x g => simulateQ_bind _ x g)]
  simp [hq]

theorem pssVerifyWith_eq_simulateQ {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : QueryImpl (hashSpec L) m) (k e : ℕ) (M S : List UInt8) (sLen : ℕ) :
    pssVerifyWith (fun x => H x) k e M S sLen = simulateQ H (pssVerifyWith hq k e M S sLen) := by
  rw [pssVerifyWith_natural (fun x => simulateQ H x) (fun a => simulateQ_pure _ a)
    (fun x g => simulateQ_bind _ x g)]
  simp [hq]

theorem hashLazy_proj (X : List UInt8) (s : St L) :
    Prod.map id St.cache <$> (hashLazy X).run s = ((hashSpec L).randomOracle X).run s.cache := by
  rw [randomOracle.run_eq]
  simp only [hashLazy, StateT.run_bind, StateT.run_get, pure_bind]
  cases h : s.cache X with
  | some v => simp
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, StateT.run_set,
      pure_bind, StateT.run_pure, map_bind, map_pure]
    refine bind_congr fun v => ?_
    simp [St.put, h]

theorem map_run_simulateQ_frame {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ τ : Type}
    (H₁ : QueryImpl spec (StateT σ₁ ProbComp)) (H₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (proj : σ₁ → σ₂) (frame : σ₁ → τ)
    (h : ∀ t s, (fun z => (z.1, frame z.2, proj z.2)) <$> (H₁ t).run s =
      (fun z => (z.1, frame s, z.2)) <$> (H₂ t).run (proj s))
    {α : Type} (oa : OracleComp spec α) (s : σ₁) :
    (fun z => (z.1, frame z.2, proj z.2)) <$> (simulateQ H₁ oa).run s =
      (fun z => (z.1, frame s, z.2)) <$> (simulateQ H₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    have key : ∀ z : spec.Range t × σ₁,
        (fun w => (w.1, frame w.2, proj w.2)) <$> (simulateQ H₁ (k z.1)).run z.2 =
          (fun q : spec.Range t × τ × σ₂ =>
            (fun w => (w.1, q.2.1, w.2)) <$> (simulateQ H₂ (k q.1)).run q.2.2)
            (z.1, frame z.2, proj z.2) := fun z => ih z.1 z.2
    simp only [key]
    rw [show ((H₁ t).run s >>= fun a => (fun w => (w.1, frame a.2, w.2)) <$>
        (simulateQ H₂ (k a.1)).run (proj a.2)) =
        ((fun z => (z.1, frame z.2, proj z.2)) <$> (H₁ t).run s) >>=
          (fun q => (fun w => (w.1, q.2.1, w.2)) <$> (simulateQ H₂ (k q.1)).run q.2.2) by
      rw [bind_map_left], h t s, bind_map_left]

theorem hashLazy_frame (X : List UInt8) (s : St L) :
    (fun z => (z.1, z.2.log, z.2.cache)) <$> (hashLazy X).run s =
      (fun z => (z.1, s.log, z.2)) <$> ((hashSpec L).randomOracle X).run s.cache := by
  rw [randomOracle.run_eq]
  simp only [hashLazy, StateT.run_bind, StateT.run_get, pure_bind]
  cases h : s.cache X with
  | some v => simp
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, StateT.run_set,
      pure_bind, StateT.run_pure, map_bind, map_pure]
    refine bind_congr fun v => ?_
    simp [St.put, h]

theorem randomOracle_twice {β : Type} (X : List UInt8)
    (f : Vector UInt8 L → Vector UInt8 L → StateT (hashSpec L).QueryCache ProbComp β) :
    (do let v ← (hashSpec L).randomOracle X; let w ← (hashSpec L).randomOracle X; f v w) =
      (do let v ← (hashSpec L).randomOracle X; f v v) := by
  ext c : 1
  simp only [StateT.run_bind, randomOracle.run_eq]
  cases h : c X with
  | some v => simp [h]
  | none => simp

section Base

variable (H : QueryImpl (hashSpec L) (StateT (St L) ProbComp))
  (P : QueryImpl (progSpec L) (StateT (St L) ProbComp))

@[simp] theorem simulateQ_hashE (X : List UInt8) : simulateQ (baseB H P) (hashE X) = H X := by
  simp [hashE, baseB]

@[simp] theorem simulateQ_logE (M : List UInt8) (v : Vector UInt8 L) :
    simulateQ (baseB H P) (logE M v) = (logB (M, v) : StateT (St L) ProbComp Unit) := by
  simp [logE, baseB]

@[simp] theorem simulateQ_progE (M' : List UInt8) :
    simulateQ (baseB H P) (progE M') = P M' := by
  simp [progE, baseB]

theorem run_simulateQ_unifB {α : Type} (p : ProbComp α) (s : St L) :
    (simulateQ (unifB (L := L)) p).run s = (·, s) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, unifB]
    simp only [StateT.run_monadLift, bind_assoc, pure_bind, map_bind]
    exact bind_congr fun u => ih u

theorem run_simulateQ_unifE {α : Type} (p : ProbComp α) (s : St L) :
    (simulateQ (baseB H P) (unifE p)).run s = (·, s) <$> p := by
  rw [unifE, ← QueryImpl.simulateQ_compose]
  rw [show (baseB H P ∘ₛ fun k => liftM ((ExtSpec L).query (.inl (.inl (.inl k))))) = unifB from by
    ext k; simp [baseB]]
  exact run_simulateQ_unifB p s

end Base

theorem randomOracle_hash_then_sign (k d : ℕ) (salt M : List UInt8) :
    simulateQ (hashSpec L).randomOracle (hq M >>= fun _ => pssSignWith hq ⟨k, d⟩ salt M) =
      simulateQ (hashSpec L).randomOracle (pssSignWith hq ⟨k, d⟩ salt M) := by
  obtain ⟨K, hK⟩ : ∃ K : Vector UInt8 L → OracleComp (hashSpec L) (List UInt8),
      pssSignWith hq ⟨k, d⟩ salt M = hq M >>= K :=
    ⟨_, by unfold pssSignWith emsaPssEncodeWith; simp only [bind_assoc]; rfl⟩
  rw [hK]
  simp only [simulateQ_bind, hq, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map]
  exact randomOracle_twice M fun _ w => simulateQ _ (K w)

theorem signLazy_frame (G : ProbComp RsaKey) (n e d : ℕ) (M : List UInt8) (s : St L) :
    (fun z => (z.1, z.2.log.map Prod.fst, z.2.cache)) <$>
        (simulateQ (baseB hashLazy progLazy) (signLazy n d M)).run s =
      (fun z => (z.1, s.log.map Prod.fst ++ [M], z.2)) <$>
        (simulateQ (hashSpec L).romImpl ((scheme L G).sign ⟨n, e⟩ ⟨n, d⟩ M)).run s.cache := by
  have hcore : ∀ salt : Vector UInt8 L,
      (hashLazy M >>= fun mH =>
          simulateQ (baseB hashLazy progLazy) (pssSignWith hashE ⟨n, d⟩ salt.toList M) >>= fun σ =>
          (pure (σ, mH) : StateT (St L) ProbComp _)) =
        simulateQ hashLazy (hq M >>= fun mH => pssSignWith hq ⟨n, d⟩ salt.toList M >>= fun σ =>
          pure (σ, mH)) := by
    intro salt
    rw [pssSignWith_natural (fun x => simulateQ (baseB hashLazy progLazy) x)
      (fun a => simulateQ_pure _ a) (fun x g => simulateQ_bind _ x g)]
    simp only [simulateQ_hashE]
    rw [pssSignWith_eq_simulateQ]
    simp [hq]
  have hro : ∀ salt : Vector UInt8 L,
      simulateQ (hashSpec L).romImpl (pssSignWith hashQuery ⟨n, d⟩ salt.toList M) =
        Prod.fst <$> simulateQ (hashSpec L).randomOracle
          (hq M >>= fun mH => pssSignWith hq ⟨n, d⟩ salt.toList M >>= fun σ => pure (σ, mH)) := by
    intro salt
    rw [pssSignWith_natural (fun x => simulateQ (hashSpec L).romImpl x)
      (fun a => simulateQ_pure _ a) (fun x g => simulateQ_bind _ x g)]
    rw [← simulateQ_map, show (Prod.fst <$> (hq M >>= fun mH => pssSignWith hq ⟨n, d⟩ salt.toList M >>=
        fun σ => pure (σ, mH))) = (hq M >>= fun _ => pssSignWith hq ⟨n, d⟩ salt.toList M) by
      simp [map_bind]]
    rw [randomOracle_hash_then_sign, ← pssSignWith_eq_simulateQ]
    congr 1; funext x
    simp [hashQuery]
  simp only [signLazy, scheme, pssSign, simulateQ_bind, StateT.run_bind, run_simulateQ_unifE,
    bind_map_left, map_bind]
  rw [simulateQ_romImpl_liftM_run, bind_map_left]
  refine bind_congr fun salt => ?_
  rw [hro, StateT.run_map, Functor.map_map]
  have hfr := map_run_simulateQ_frame hashLazy (hashSpec L).randomOracle St.cache St.log
    hashLazy_frame (hq M >>= fun mH => pssSignWith hq ⟨n, d⟩ salt.toList M >>= fun σ => pure (σ, mH)) s
  rw [← hcore] at hfr
  have hfr' := congrArg (fun x => (fun z : (List UInt8 × Vector UInt8 L) × _ × _ =>
    (z.1.1, z.2.1.map Prod.fst ++ [M], z.2.2)) <$> x) hfr
  simp only [Functor.map_map] at hfr'
  rw [← hfr']
  simp only [StateT.run_bind, simulateQ_hashE, simulateQ_logE, simulateQ_pure, map_bind,
    StateT.run_pure, pure_bind, logB, StateT.run_modify, map_pure]
  simp

abbrev SignLog := QueryLog (List UInt8 →ₒ List UInt8)

noncomputable def expInner (G : ProbComp RsaKey) (n e d : ℕ) :
    QueryImpl (ForgerOracles L) (WriterT SignLog (OracleComp (unifSpec + hashSpec L))) :=
  (unifSpec + hashSpec L).passthrough + (scheme L G).signingOracle ⟨n, e⟩ ⟨n, d⟩

noncomputable def expImpl (G : ProbComp RsaKey) (n e d : ℕ) :
    QueryImpl (ForgerOracles L) (StateT ((hashSpec L).QueryCache × List (List UInt8)) ProbComp) :=
  fun t => StateT.mk fun p =>
    (fun q => (q.1.1, (q.2, p.2 ++ q.1.2.map (·.1)))) <$>
      (simulateQ (hashSpec L).romImpl ((expInner G n e d t).run)).run p.1

theorem run_simulateQ_expImpl (G : ProbComp RsaKey) (n e d : ℕ) {α : Type} (oa : OracleComp (ForgerOracles L) α)
    (c : (hashSpec L).QueryCache) (l : List (List UInt8)) :
    (simulateQ (expImpl G n e d) oa).run (c, l) =
      (fun q => (q.1.1, (q.2, l ++ q.1.2.map (·.1)))) <$>
        (simulateQ (hashSpec L).romImpl ((simulateQ (expInner G n e d) oa).run)).run c := by
  induction oa using OracleComp.inductionOn generalizing c l with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, WriterT.run_bind', map_bind]
    simp only [expImpl, StateT.run_mk, bind_map_left, ih]
    refine bind_congr fun q => ?_
    simp [List.map_append, List.append_assoc]

theorem outer1_step (G : ProbComp RsaKey) (n e d : ℕ) (t : (ForgerOracles L).Domain) (s : St L) :
    (fun z => (z.1, (), z.2.cache, z.2.log.map Prod.fst)) <$>
        (outerB hashLazy progLazy (signLazy n d) t).run s =
      (fun z => (z.1, (), z.2)) <$> (expImpl G n e d t).run (s.cache, s.log.map Prod.fst) := by
  rcases t with (k | X) | M
  · simp [outerB, baseB, unifB, expImpl, expInner, OracleSpec.passthrough]
    have := unifFwdImpl.simulateQ_run (hashSpec := hashSpec L) (liftM (unifSpec.query k)) s.cache
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] at this
    rw [this]; simp
  · have h := congrArg (fun x => (fun z : Vector UInt8 L × List (List UInt8 × Vector UInt8 L) ×
      (hashSpec L).QueryCache => (z.1, (), z.2.2, z.2.1.map Prod.fst)) <$> x) (hashLazy_frame X s)
    simp only [Functor.map_map] at h
    simp only [outerB, baseB, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    refine h.trans ?_
    simp [expImpl, expInner, OracleSpec.passthrough]
  · have h := congrArg (fun x => (fun z : List UInt8 × List (List UInt8) ×
      (hashSpec L).QueryCache => (z.1, (), z.2.2, z.2.1)) <$> x) (signLazy_frame G n e d M s)
    simp only [Functor.map_map] at h
    simp only [outerB]
    refine h.trans ?_
    simp [expImpl, expInner, SignatureAlg.signingOracle]

theorem liftL_frame (sign : List UInt8 → OracleComp (ExtSpec L) (List UInt8)) {α : Type}
    (oa : OracleComp (unifSpec + hashSpec L) α) (s : St L) :
    (fun z => (z.1, z.2.log, z.2.cache)) <$> (simulateQ (outerB hashLazy progLazy sign) (liftL oa)).run s =
      (fun z => (z.1, s.log, z.2)) <$> (simulateQ (hashSpec L).romImpl oa).run s.cache := by
  rw [liftL, ← QueryImpl.simulateQ_compose]
  refine map_run_simulateQ_frame _ _ St.cache St.log ?_ oa s
  intro t s
  rcases t with k | X
  · simp [outerB, baseB, unifB]
    have := unifFwdImpl.simulateQ_run (hashSpec := hashSpec L) (liftM (unifSpec.query k)) s.cache
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] at this
    rw [this]; simp
  · simp only [QueryImpl.apply_compose, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, outerB, baseB, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr]
    exact hashLazy_frame X s

theorem adv_frame (G : ProbComp RsaKey) (n e d : ℕ) {α : Type} (oa : OracleComp (ForgerOracles L) α) :
    (fun z => (z.1, (), z.2.cache, z.2.log.map Prod.fst)) <$>
        (simulateQ (outerB hashLazy progLazy (signLazy n d)) oa).run St.init =
      (fun q => (q.1.1, (), q.2, q.1.2.map (·.1))) <$>
        (simulateQ (hashSpec L).romImpl ((simulateQ (expInner G n e d) oa).run)).run ∅ := by
  have h := map_run_simulateQ_frame (outerB hashLazy progLazy (signLazy n d)) (expImpl G n e d)
    (fun s => (s.cache, s.log.map Prod.fst)) (fun _ => ()) (outer1_step G n e d) oa St.init
  refine h.trans ?_
  rw [show ((St.init : St L).cache, (St.init : St L).log.map Prod.fst) = (∅, []) from rfl,
    run_simulateQ_expImpl]
  simp [Functor.map_map]

theorem prEvent_const' {ι : Type} {spec : OracleSpec ι} [spec.AnswerMeasure] {α : Type}
    (mx : OracleComp spec α) (c : Prop) [Decidable c] :
    Pr{let _ ← mx}[c] = if c then 1 else 0 := by
  by_cases hc : c
  · rw [if_pos hc]; exact prEvent_const_of_lossless mx (OracleComp.prEvent_true_eq_one mx) hc
  · rw [if_neg hc]; exact prEvent_const_of_not mx hc

theorem prEvent_hash_step (sign : List UInt8 → OracleComp (ExtSpec L) (List UInt8))
    (M S : List UInt8) (b : Bool) (t : St L) :
    let H := (simulateQ (outerB hashLazy progLazy sign) (liftL (hashQuery M))).run t
    Pr{let x ← H >>= fun p => (pure ((M, S, b, p.1), p.2) : ProbComp _)}[Win x] =
      if b = true ∧ M ∉ t.log.map Prod.fst then 1 else 0 := by
  intro H
  classical
  have hh := liftL_frame sign (hashQuery M) t
  have e1 : Pr{let x ← H >>= fun p => (pure ((M, S, b, p.1), p.2) : ProbComp _)}[Win x] =
      Pr{let q ← (fun z => (z.1, z.2.log, z.2.cache)) <$> H}[b = true ∧ M ∉ q.2.1.map Prod.fst] := by
    simp only [bind_pure_comp, prEvent_map]
    rfl
  rw [e1]
  have hh' : (fun z => (z.1, z.2.log, z.2.cache)) <$> H =
      (fun z => (z.1, t.log, z.2)) <$> (simulateQ (hashSpec L).romImpl (hashQuery M)).run t.cache :=
    hh
  rw [hh', prEvent_map]
  exact prEvent_const' _ (b = true ∧ M ∉ t.log.map Prod.fst)

theorem prEvent_cont1 (G : ProbComp RsaKey) (sign : List UInt8 → OracleComp (ExtSpec L) (List UInt8))
    (pk : PublicKey) (MS : List UInt8 × List UInt8) (s : St L) :
    let V := (simulateQ (outerB hashLazy progLazy sign) (do
        let v ← liftL ((scheme L G).verify pk MS.1 MS.2)
        let hM ← liftL (hashQuery MS.1)
        pure (MS.1, MS.2, v, hM))).run s
    let R := (simulateQ (hashSpec L).romImpl ((scheme L G).verify pk MS.1 MS.2)).run s.cache
    Pr{let z ← V}[Win z] = Pr{let w ← R}[w.1 = true ∧ MS.1 ∉ s.log.map Prod.fst] := by
  intro V R
  classical
  have hv := liftL_frame sign ((scheme L G).verify pk MS.1 MS.2) s
  simp only [V, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rw [prEvent_bind_congr _ _ (fun p : Bool × St L => (pure (p.1, p.2.log) : ProbComp _)) _
    (fun q => q.1 = true ∧ MS.1 ∉ q.2.map Prod.fst)
    (fun p => (prEvent_hash_step sign MS.1 MS.2 p.1 p.2).trans (prEvent_pure _ _).symm)]
  rw [bind_pure_comp, prEvent_map]
  have hv' := congrArg (fun x => (fun z : Bool × List (List UInt8 × Vector UInt8 L) ×
    (hashSpec L).QueryCache => (z.1, z.2.1)) <$> x) hv
  simp only [Functor.map_map] at hv'
  set V0 := (simulateQ (outerB hashLazy progLazy sign) (liftL ((scheme L G).verify pk MS.1 MS.2))).run s
  have e2 : Pr{let p ← V0}[(p.1, p.2.log).1 = true ∧ MS.1 ∉ (p.1, p.2.log).2.map Prod.fst] =
      Pr{let q ← (fun p : Bool × St L => (p.1, p.2.log)) <$> V0}[q.1 = true ∧
        MS.1 ∉ q.2.map Prod.fst] :=
    (prEvent_map V0 (fun p : Bool × St L => (p.1, p.2.log))
      (fun q => q.1 = true ∧ MS.1 ∉ q.2.map Prod.fst)).symm
  rw [e2, hv', prEvent_map]

theorem prEvent_bind_congr' {α : Type} (A : ProbComp α) (g₁ g₂ : α → ProbComp Prop)
    (h : ∀ a, prEvent (g₁ a) = prEvent (g₂ a)) : prEvent (A >>= g₁) = prEvent (A >>= g₂) := by
  have := prEvent_bind_congr A g₁ g₂ (fun x => x) (fun x => x)
    (fun a => by simpa only [id_map'] using h a)
  simpa only [id_map'] using this

noncomputable def expKey (G : ProbComp RsaKey) (adv : SignatureAlg.UnforgeableAdversary (scheme L G))
    (n e d : ℕ) : OracleComp (unifSpec + hashSpec L) Bool := do
  let z ← (scheme L G).runWithSigningOracle ⟨n, e⟩ ⟨n, d⟩ (adv.main ⟨n, e⟩)
  let v ← (scheme L G).verify ⟨n, e⟩ z.1.1 z.1.2
  pure (!z.2.wasQueried z.1.1 && v)

theorem prEvent_game1 (G : ProbComp RsaKey) (adv : SignatureAlg.UnforgeableAdversary (scheme L G))
    (n e d : ℕ) :
    Pr{let z ← game (outerB hashLazy progLazy (signLazy n d)) adv ⟨n, e⟩}[Win z] =
      Pr{let b ← (simulateQ (hashSpec L).romImpl (expKey G adv n e d)).run' ∅}[b = true] := by
  classical
  have hg : game (outerB hashLazy progLazy (signLazy n d)) adv ⟨n, e⟩ =
      (simulateQ (outerB hashLazy progLazy (signLazy n d)) (adv.main ⟨n, e⟩)).run St.init >>= fun z =>
        (simulateQ (outerB hashLazy progLazy (signLazy n d)) (do
          let v ← liftL ((scheme L G).verify ⟨n, e⟩ z.1.1 z.1.2)
          let hM ← liftL (hashQuery z.1.1)
          pure (z.1.1, z.1.2, v, hM))).run z.2 := by
    simp only [game, gameO, simulateQ_bind, StateT.run_bind]
  rw [hg, prEvent_bind_congr _ _ (fun z : (List UInt8 × List UInt8) × St L =>
      (fun w : Bool × (hashSpec L).QueryCache =>
        decide (w.1 = true ∧ z.1.1 ∉ z.2.log.map Prod.fst)) <$>
      (simulateQ (hashSpec L).romImpl ((scheme L G).verify ⟨n, e⟩ z.1.1 z.1.2)).run z.2.cache)
    _ (· = true) (fun z => by rw [prEvent_cont1, prEvent_map]; simp)]
  rw [show ((simulateQ (outerB hashLazy progLazy (signLazy n d)) (adv.main ⟨n, e⟩)).run St.init >>= fun z =>
      (fun w : Bool × (hashSpec L).QueryCache =>
        decide (w.1 = true ∧ z.1.1 ∉ z.2.log.map Prod.fst)) <$>
      (simulateQ (hashSpec L).romImpl ((scheme L G).verify ⟨n, e⟩ z.1.1 z.1.2)).run z.2.cache) =
      ((fun z => (z.1, (), z.2.cache, z.2.log.map Prod.fst)) <$>
        (simulateQ (outerB hashLazy progLazy (signLazy n d)) (adv.main ⟨n, e⟩)).run St.init) >>= fun q =>
      (fun w : Bool × (hashSpec L).QueryCache => decide (w.1 = true ∧ q.1.1 ∉ q.2.2.2)) <$>
      (simulateQ (hashSpec L).romImpl ((scheme L G).verify ⟨n, e⟩ q.1.1 q.1.2)).run q.2.2.1 by
    rw [bind_map_left]]
  rw [adv_frame G n e d, bind_map_left]
  simp only [expKey, SignatureAlg.runWithSigningOracle_def, simulateQ_bind, simulateQ_pure,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind]
  rw [show expInner G n e d = (unifSpec + hashSpec L).passthrough +
    (scheme L G).signingOracle ⟨n, e⟩ ⟨n, d⟩ from rfl]
  refine prEvent_bind_congr' _ _ _ fun q => ?_
  simp only [map_pure, Functor.map_map, bind_pure_comp]
  congr 2
  funext w
  simp [QueryLog.wasQueried, QueryLog.getQ_ne_nil_iff_mem_map_fst, and_comm]

theorem hashLazy_twice {β : Type} (X : List UInt8)
    (f : Vector UInt8 L → Vector UInt8 L → StateT (St L) ProbComp β) :
    (do let v ← hashLazy X; let w ← hashLazy X; f v w) = (do let v ← hashLazy X; f v v) := by
  ext s : 1
  simp only [StateT.run_bind, hashLazy, StateT.run_get, pure_bind]
  cases h : s.cache X with
  | some v => simp [h]
  | none => simp [St.put, h]

theorem hashLazy_twice' {β : Type} (X : List UInt8) (Y' : Vector UInt8 L → List UInt8)
    (f : Vector UInt8 L → Vector UInt8 L → Vector UInt8 L → StateT (St L) ProbComp β) :
    (do let v ← hashLazy X; let u ← hashLazy (Y' v); let w ← hashLazy X; f v u w) =
      (do let v ← hashLazy X; let u ← hashLazy (Y' v); f v u v) := by
  ext s : 1
  simp only [StateT.run_bind, hashLazy, StateT.run_get, pure_bind]
  cases h : s.cache X with
  | some v =>
    simp only [StateT.run_pure, pure_bind]
    by_cases hXY : Y' v = X
    · rw [hXY]; simp [h]
    cases h2 : s.cache (Y' v) with
    | some u => simp [h]
    | none => simp [St.put, h, h2, Ne.symm hXY]
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
      StateT.run_set, pure_bind, StateT.run_pure]
    refine bind_congr fun v => ?_
    by_cases hXY : Y' v = X
    · rw [hXY]; simp [St.put, h]
    cases h2 : s.cache (Y' v) with
    | some u => simp [St.put, h, h2, hXY]
    | none => simp [St.put, h, h2, hXY, Ne.symm hXY]

theorem pssSignWith_split (n d : ℕ) (salt : Vector UInt8 L) (M : List UInt8)
    (hn : ¬ Spec.ceilDiv (Spec.Modarith.bits n - 1) 8 < L + L + 2) :
    ∃ K : Vector UInt8 L → Vector UInt8 L → OracleComp (hashSpec L) (List UInt8),
      pssSignWith hq ⟨n, d⟩ salt.toList M =
        hq M >>= fun v => hq (mPrime v salt) >>= K v := by
  have hn' : ¬ Spec.ceilDiv (Spec.Modarith.bits n - 1) 8 < L + salt.toList.length + 2 := by
    simpa using hn
  exact ⟨_, by
    unfold pssSignWith emsaPssEncodeWith
    simp only [bind_assoc, hn', if_false]
    rfl⟩

theorem simulateQ_signEager_lazy (n d : ℕ) (M : List UInt8)
    (hn : ¬ Spec.ceilDiv (Spec.Modarith.bits n - 1) 8 < L + L + 2) :
    simulateQ (baseB (L := L) hashLazy progLazy) (signEager n d M) =
      simulateQ (baseB hashLazy progLazy) (signLazy n d M) := by
  have hsign : ∀ salt : Vector UInt8 L,
      simulateQ (baseB (L := L) hashLazy progLazy) (pssSignWith hashE ⟨n, d⟩ salt.toList M) =
        simulateQ hashLazy (pssSignWith hq ⟨n, d⟩ salt.toList M) := by
    intro salt
    rw [pssSignWith_natural (fun x => simulateQ (baseB hashLazy progLazy) x)
      (fun a => simulateQ_pure _ a) (fun x g => simulateQ_bind _ x g)]
    simp only [simulateQ_hashE]
    exact pssSignWith_eq_simulateQ _ _ _ _
  simp only [signEager, signLazy, simulateQ_bind, simulateQ_hashE, simulateQ_progE, hsign]
  congr 1; funext salt
  obtain ⟨K, hK⟩ := pssSignWith_split n d salt M hn
  simp only [hK, simulateQ_bind, hq, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, progLazy, bind_assoc]
  rw [hashLazy_twice' M (fun x => mPrime x salt) (fun x _ x2 => do
      let x3 ← hashLazy (mPrime x2 salt)
      let x4 ← simulateQ hashLazy (K x2 x3)
      simulateQ (baseB hashLazy hashLazy) (logE M x)
      simulateQ (baseB hashLazy hashLazy) (pure x4)),
    hashLazy_twice M (fun x x1 => do
      let x2 ← hashLazy (mPrime x1 salt)
      let x3 ← simulateQ hashLazy (K x1 x2)
      simulateQ (baseB hashLazy hashLazy) (logE M x)
      simulateQ (baseB hashLazy hashLazy) (pure x3))]
  refine bind_congr fun x => ?_
  exact hashLazy_twice (mPrime x salt) (fun _ x3 => do
      let x4 ← simulateQ hashLazy (K x x3)
      simulateQ (baseB hashLazy hashLazy) (logE M x)
      simulateQ (baseB hashLazy hashLazy) (pure x4))

theorem outerB_lazy_signEager (n d : ℕ)
    (hn : ¬ Spec.ceilDiv (Spec.Modarith.bits n - 1) 8 < L + L + 2) :
    outerB (L := L) hashLazy progLazy (signEager n d) = outerB hashLazy progLazy (signLazy n d) := by
  funext t
  rcases t with t | M
  · rfl
  · exact simulateQ_signEager_lazy n d M hn

end RsaPss.Proofs.Euf
