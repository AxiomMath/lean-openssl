module

public import RsaPss.Proofs.PM
public import RsaPss.Proofs.Machine.Basic

@[expose] public section

open OracleSpec OracleComp

namespace RsaPss.Proofs.Mach

open PM

def loopC (cond : Nat) (body : View → ProbComp (View × Nat)) : Nat → View → ProbComp (View × Nat)
  | 0, v => pure (v, 0)
  | k + 1, v =>
    if v.1 cond ≠ .num 0 then do
      let (v₁, c₁) ← body v
      let (v₂, c₂) ← loopC cond body k v₁
      pure (v₂, c₁ + c₂ + 1)
    else pure (v, 1)

abbrev lookVal (v : View) (t k : Nat) : Val := findVal (v.2 t) (v.1 k).toBytes

def execC : Stmt → View → ProbComp (View × Nat)
  | .skip, v => pure (v, 1)
  | .seq a b, v => do
    let (v₁, c₁) ← execC a v
    let (v₂, c₂) ← execC b v₁
    pure (v₂, c₁ + c₂)
  | .const d x, v => pure (upd v d x, linear [] x.size)
  | .op d o args, v =>
    pure (upd v d (o.eval (args.map v.1)),
      o.priceOf (args.map v.1))
  | .sample d b, v =>
    (fun x => (upd v d (.num x), linear [(v.1 b).size] (Val.num x).size)) <$>
      sampleNat (v.1 b).toNat
  | .sampleBytes d k, v =>
    (fun u => (upd v d (.bytes u), Machine.Lib.sampleBytesCost (v.1 k).toNat (v.1 k).size)) <$>
      sampleList (v.1 k).toNat
  | .ite c a b, v =>
    (fun q => (q.1, q.2 + 1)) <$> if v.1 c ≠ .num 0 then execC a v else execC b v
  | .loop f c body, v =>
    (fun q => (q.1, q.2 + 1)) <$> loopC c (execC body) (v.1 f).toNat v
  | .lookup d t k, v =>
    pure (upd v d (lookVal v t k), 3 * linear [(v.1 k).size] (lookVal v t k).size)
  | .insert t k x, v =>
    pure (ins v t (v.1 k).toBytes (v.1 x).toBytes, 5 * linear [(v.1 k).size, (v.1 x).size] 0 + 10)

def loopCM (cond : Nat) (body : MView → ProbComp (MView × Nat)) :
    Nat → MView → ProbComp (MView × Nat)
  | 0, v => pure (v, 0)
  | k + 1, v =>
    if v.1 cond ≠ .num 0 then do
      let (v₁, c₁) ← body v
      let (v₂, c₂) ← loopCM cond body k v₁
      pure (v₂, c₁ + c₂ + 1)
    else pure (v, 1)

abbrev lookValM (v : MView) (t k : Nat) : Val := (v.2 t (v.1 k).toBytes).elim (.num 0) .bytes

def execCM : Stmt → MView → ProbComp (MView × Nat)
  | .skip, v => pure (v, 1)
  | .seq a b, v => do
    let (v₁, c₁) ← execCM a v
    let (v₂, c₂) ← execCM b v₁
    pure (v₂, c₁ + c₂)
  | .const d x, v => pure ((Function.update v.1 d x, v.2), linear [] x.size)
  | .op d o args, v =>
    pure ((Function.update v.1 d (o.eval (args.map v.1)), v.2),
      o.priceOf (args.map v.1))
  | .sample d b, v =>
    (fun x => ((Function.update v.1 d (.num x), v.2), linear [(v.1 b).size] (Val.num x).size)) <$>
      sampleNat (v.1 b).toNat
  | .sampleBytes d k, v =>
    (fun u => ((Function.update v.1 d (.bytes u), v.2),
      Machine.Lib.sampleBytesCost (v.1 k).toNat (v.1 k).size)) <$>
      sampleList (v.1 k).toNat
  | .ite c a b, v =>
    (fun q => (q.1, q.2 + 1)) <$> if v.1 c ≠ .num 0 then execCM a v else execCM b v
  | .loop f c body, v =>
    (fun q => (q.1, q.2 + 1)) <$> loopCM c (execCM body) (v.1 f).toNat v
  | .lookup d t k, v =>
    pure ((Function.update v.1 d (lookValM v t k), v.2),
      3 * linear [(v.1 k).size] (lookValM v t k).size)
  | .insert t k x, v => pure ((v.1, Function.update v.2 t fun k' =>
      (v.2 t k').or (if k' = (v.1 k).toBytes then some (v.1 x).toBytes else none)),
      5 * linear [(v.1 k).size, (v.1 x).size] 0 + 10)

def obs (s : State) : MView × Nat × Nat := (view s, s.cost, s.io)

def addC (t : MView × Nat × Nat) (q : MView × Nat) : MView × Nat × Nat := (q.1, t.2.1 + q.2, t.2.2)

theorem bind_obs {m : ProbComp (Unit × State)} {k : State → ProbComp (Unit × State)}
    {G : MView × Nat × Nat → ProbComp (MView × Nat × Nat)}
    (hk : ∀ s, (fun p => obs p.2) <$> k s = G (obs s)) :
    (fun p => obs p.2) <$> (m >>= fun p => k p.2) = ((fun p => obs p.2) <$> m) >>= G := by
  rw [map_bind, bind_map_left]; exact bind_congr fun p => hk p.2

theorem addC_seq (t : MView × Nat × Nat) (q₁ q₂ : MView × Nat) :
    addC (addC t q₁) q₂ = addC t (q₂.1, q₁.2 + q₂.2) := by
  simp only [addC, Nat.add_assoc]

theorem addC_step (s : State) (q : MView × Nat) :
    addC (obs { s with cost := s.cost + 1 }) q = addC (obs s) (q.1, q.2 + 1) := by
  simp only [addC, obs, Prod.mk.injEq, and_true, true_and]; omega

theorem addC_loop (s : State) (q₁ q₂ : MView × Nat) :
    addC (addC (obs { s with cost := s.cost + 1 }) q₁) q₂ =
      addC (obs s) (q₂.1, q₁.2 + q₂.2 + 1) := by
  simp only [addC, obs, Prod.mk.injEq, and_true, true_and]; omega

theorem loopAux_cost (cond : Nat) (body : M Unit) (bodyC : MView → ProbComp (MView × Nat))
    (hb : ∀ s, (fun p => obs p.2) <$> body.run s = addC (obs s) <$> bodyC (view s)) :
    ∀ (k : Nat) (s : State),
      (fun p => obs p.2) <$> (loopAux cond body k).run s = addC (obs s) <$> loopCM cond bodyC k (view s)
  | 0, s => by simp [loopAux, loopCM, addC, obs]
  | k + 1, s => by
    by_cases hc : s.regs cond = .num 0
    · simp [loopAux, loopCM, PM.pay, PM.read, hc, view, addC, obs]
    · rw [show (loopAux cond body (k + 1)).run s = body.run { s with cost := s.cost + 1 } >>=
          fun p => (loopAux cond body k).run p.2 by simp [loopAux, PM.pay, PM.read, hc]]
      rw [bind_obs (G := fun t => addC t <$> loopCM cond bodyC k t.1) (loopAux_cost cond body bodyC hb k),
        hb, bind_map_left]
      simp only [loopCM, view, ne_eq, hc, not_false_eq_true, if_true, map_bind, map_pure]
      refine bind_congr fun q₁ => ?_
      rw [map_eq_bind_pure_comp]
      exact bind_congr fun q₂ => congrArg pure (addC_loop s q₁ q₂)

theorem exec_costM : ∀ (st : Stmt) (s : State),
    (fun p => obs p.2) <$> (exec st).run s = addC (obs s) <$> execCM st (view s)
  | .skip, s => by simp [exec, execCM, PM.pay, view, obs, addC]
  | .seq a b, s => by
    simp only [exec, execCM, StateT.run_bind]
    rw [bind_obs (G := fun t => addC t <$> execCM b t.1) (exec_costM b), exec_costM a, bind_map_left,
      map_bind]
    refine bind_congr fun q₁ => ?_
    simp only [map_bind, map_pure]
    rw [map_eq_bind_pure_comp]
    exact bind_congr fun q₂ => congrArg pure (addC_seq _ q₁ q₂)
  | .const d x, s => by simp [exec, execCM, emit, PM.pay, PM.write, view, obs, addC]
  | .op d o args, s => by
    simp [exec, execCM, emit, PM.pay, PM.write, view, StateT.run_bind, mapM_read_run, obs,
      addC]
  | .sample d b, s => by
    simp [exec, execCM, emit, sampleNat, PM.pay, PM.write, PM.read, view, obs, addC]
  | .sampleBytes d k, s => by
    simp [exec, execCM, emit, sampleList, PM.pay, PM.write, PM.read, view, obs, addC]
    rfl
  | .ite c a b, s => by
    simp only [exec, execCM, PM.pay, PM.read, StateT.run_bind, StateT.run_modify,
      StateT.run_get, pure_bind]
    rw [Functor.map_map]
    by_cases hc : s.regs c = .num 0
    · simp only [hc, view, ne_eq, not_true_eq_false, if_false, StateT.run_pure, pure_bind]
      rw [exec_costM b]
      exact congrArg (· <$> _) (funext (addC_step s))
    · simp only [hc, view, ne_eq, not_false_eq_true, if_true, StateT.run_pure, pure_bind]
      rw [exec_costM a]
      exact congrArg (· <$> _) (funext (addC_step s))
  | .loop f c body, s => by
    simp only [exec, execCM, PM.pay, PM.read, StateT.run_bind, StateT.run_modify,
      StateT.run_get, pure_bind, StateT.run_pure]
    rw [loopAux_cost c (exec body) (execCM body) (exec_costM body), Functor.map_map]
    exact congrArg (· <$> _) (funext (addC_step s))
  | .lookup d t k, s => by
    simp [exec, execCM, emit, PM.pay, PM.write, PM.read, view, obs, addC]
  | .insert t k x, s => by
    simp [exec, execCM, PM.pay, PM.read, view, obs, addC]; rfl

def toMapC (q : View × Nat) : MView × Nat := (toMap q.1, q.2)

theorem loopCM_toMap {cond : Nat} {bodyC : View → ProbComp (View × Nat)}
    {bodyM : MView → ProbComp (MView × Nat)}
    (hb : ∀ v, bodyM (toMap v) = toMapC <$> bodyC v) :
    ∀ k v, loopCM cond bodyM k (toMap v) = toMapC <$> loopC cond bodyC k v
  | 0, v => by simp [loopCM, loopC, toMapC]
  | k + 1, v => by
    by_cases hc : v.1 cond = .num 0
    · simp [loopCM, loopC, toMap, toMapC, hc]
    · simp only [loopCM, loopC, toMap, hc, ne_eq, not_false_eq_true, if_true]
      rw [show (v.1, fun i => listMap (v.2 i)) = toMap v from rfl, hb, bind_map_left, map_bind]
      refine bind_congr fun q₁ => ?_
      rw [show toMapC q₁ = (toMap q₁.1, q₁.2) from rfl, loopCM_toMap hb k q₁.1, bind_map_left,
        map_bind]
      simp [toMapC]

theorem execCM_toMap : ∀ (st : Stmt) (v : View), execCM st (toMap v) = toMapC <$> execC st v
  | .skip, v => by simp [execCM, execC, toMapC]
  | .seq a b, v => by
    simp only [execCM, execC, execCM_toMap a, bind_map_left, map_bind]
    refine bind_congr fun q₁ => ?_
    rw [show toMapC q₁ = (toMap q₁.1, q₁.2) from rfl, execCM_toMap b q₁.1, bind_map_left]
    simp [toMapC]
  | .const d x, v => by simp [execCM, execC, toMap, toMapC, upd]
  | .op d o args, v => by simp [execCM, execC, toMap, toMapC, upd]
  | .sample d b, v => by simp [execCM, execC, toMap, toMapC, upd, Functor.map_map]
  | .sampleBytes d k, v => by simp [execCM, execC, toMap, toMapC, upd, Functor.map_map]
  | .ite c a b, v => by
    by_cases hc : v.1 c = .num 0
    · simp only [execCM, execC, toMap, hc, ne_eq, not_true_eq_false, if_false, Functor.map_map]
      rw [show (v.1, fun i => listMap (v.2 i)) = toMap v from rfl, execCM_toMap b v,
        Functor.map_map]
      rfl
    · simp only [execCM, execC, toMap, hc, ne_eq, not_false_eq_true, if_true, Functor.map_map]
      rw [show (v.1, fun i => listMap (v.2 i)) = toMap v from rfl, execCM_toMap a v,
        Functor.map_map]
      rfl
  | .loop f c body, v => by
    simp only [execCM, execC, Functor.map_map]
    rw [show (v.1 f) = (toMap v).1 f from rfl, loopCM_toMap (execCM_toMap body) _ v,
      Functor.map_map]
    rfl
  | .lookup d t k, v => by simp [execCM, execC, toMap, toMapC, upd, lookValM, lookVal, findVal_listMap]
  | .insert t k x, v => by
    simp only [execCM, execC, toMap, toMapC, ins, map_pure]
    congr 3
    funext i
    by_cases hi : i = t
    · subst hi
      simp only [Function.update_self, listMap_append_single]
      funext k'
      congr 1
    · simp [Function.update_of_ne hi]

theorem exec_cost (st : Stmt) (s : State) (v : View) (hv : view s = toMap v) :
    (fun p => (view p.2, p.2.cost, p.2.io)) <$> (exec st).run s =
      (fun q => (toMap q.1, s.cost + q.2, s.io)) <$> execC st v := by
  have := exec_costM st s
  simp only [obs, addC] at this
  rw [this, hv, execCM_toMap, Functor.map_map]
  rfl

theorem loopC_view (cond : Nat) (body : View → ProbComp (View × Nat))
    (bodyR : View → ProbComp View) (hb : ∀ v, Prod.fst <$> body v = bodyR v) :
    ∀ (k : Nat) (v : View), Prod.fst <$> loopC cond body k v = loopR cond bodyR k v
  | 0, v => by simp [loopC, loopR]
  | k + 1, v => by
    simp only [loopC, loopR]
    split
    · rw [← hb, map_bind, bind_map_left]
      refine bind_congr fun q₁ => ?_
      rw [← loopC_view cond body bodyR hb k q₁.1]
      simp only [map_pure, bind_pure_comp, Functor.map_map]
    · simp

theorem execC_view : ∀ (st : Stmt) (v : View), Prod.fst <$> execC st v = execR st v
  | .skip, v => by simp [execC, execR]
  | .seq a b, v => by
    simp only [execC, execR, map_bind]
    rw [← execC_view a, bind_map_left]
    refine bind_congr fun q₁ => ?_
    rw [← execC_view b]
    simp only [map_pure, bind_pure_comp, Functor.map_map]
  | .const d x, v => by simp [execC, execR]
  | .op d o args, v => by simp [execC, execR]
  | .sample d b, v => by simp [execC, execR]
  | .sampleBytes d k, v => by simp [execC, execR]
  | .ite c a b, v => by
    simp only [execC, execR, Functor.map_map]
    split
    · exact execC_view a v
    · exact execC_view b v
  | .loop f c body, v => by
    simp only [execC, execR, Functor.map_map]
    exact loopC_view c (execC body) (execR body) (execC_view body) _ v
  | .lookup d t k, v => by simp [execC, execR]
  | .insert t k x, v => by simp [execC, execR]

end RsaPss.Proofs.Mach
