module

public import RsaPss.Proofs.PM
public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.EvalDist.Measure

@[expose] public section

open OracleSpec OracleComp

namespace RsaPss.Proofs.Mach

open PM

abbrev View := (Nat → Val) × (Nat → List (List UInt8 × List UInt8))

def upd (v : View) (r : Nat) (x : Val) : View := (Function.update v.1 r x, v.2)

def findVal (t : List (List UInt8 × List UInt8)) (k : List UInt8) : Val :=
  (t.find? (·.1 = k)).elim (.num 0) (.bytes ·.2)

def ins (v : View) (t : Nat) (k x : List UInt8) : View :=
  (v.1, Function.update v.2 t (v.2 t ++ [(k, x)]))

def loopR (cond : Nat) (body : View → ProbComp View) : Nat → View → ProbComp View
  | 0, v => pure v
  | k + 1, v => if v.1 cond ≠ .num 0 then body v >>= loopR cond body k else pure v

def sampleNat (m : Nat) : ProbComp Nat := (fun x : Fin (m - 1 + 1) => x.val) <$> $[0..m - 1]

def sampleList (k : Nat) : ProbComp (List UInt8) := Vector.toList <$> ($ᵗ Vector UInt8 k)

theorem loopR_zero (c : Nat) (body : View → ProbComp View) (v : View) :
    loopR c body 0 v = pure v := rfl

theorem loopR_succ (c : Nat) (body : View → ProbComp View) (k : Nat) (v : View) :
    loopR c body (k + 1) v = if v.1 c ≠ .num 0 then body v >>= loopR c body k else pure v := rfl

theorem loopR_stop {c : Nat} {body : View → ProbComp View} {v : View} (h : v.1 c = .num 0) :
    ∀ k, loopR c body k v = pure v
  | 0 => rfl
  | k + 1 => by simp [loopR_succ, h]

theorem loopR_inv {cond : Nat} {body : View → ProbComp View} (P : Nat → View → Prop)
    (hc : ∀ k u, P (k + 1) u → u.1 cond ≠ .num 0)
    (hb : ∀ k u, P (k + 1) u → ∃ u', body u = pure u' ∧ P k u') :
    ∀ k u, P k u → ∃ u', loopR cond body k u = pure u' ∧ P 0 u'
  | 0, u, h => ⟨u, rfl, h⟩
  | k + 1, u, h => by
    obtain ⟨u₁, h₁, hP⟩ := hb k u h
    obtain ⟨u', h', hP'⟩ := loopR_inv P hc hb k u₁ hP
    exact ⟨u', by rw [loopR_succ, if_pos (hc k u h), h₁, pure_bind, h'], hP'⟩

def execR : Stmt → View → ProbComp View
  | .skip, v => pure v
  | .seq a b, v => execR a v >>= execR b
  | .const d x, v => pure (upd v d x)
  | .op d o args, v => pure (upd v d (o.eval (args.map v.1)))
  | .sample d b, v => (fun x => upd v d (.num x)) <$> sampleNat (v.1 b).toNat
  | .sampleBytes d k, v => (fun u => upd v d (.bytes u)) <$> sampleList (v.1 k).toNat
  | .ite c a b, v => if v.1 c ≠ .num 0 then execR a v else execR b v
  | .loop f c body, v => loopR c (execR body) (v.1 f).toNat v
  | .lookup d t k, v => pure (upd v d (findVal (v.2 t) (v.1 k).toBytes))
  | .insert t k x, v => pure (ins v t (v.1 k).toBytes (v.1 x).toBytes)

noncomputable def detOut (st : Stmt) (w : View) : View :=
  @Classical.epsilon View ⟨w⟩ fun w' => execR st w = pure w'

theorem detOut_eq {st : Stmt} {w w' : View} (h : execR st w = pure w') : detOut st w = w' := by
  have := @Classical.epsilon_spec View (fun w' => execR st w = pure w') ⟨w', h⟩
  unfold detOut
  exact (OracleComp.pure_inj _ _).1 (this.symm.trans h)

def writes : Stmt → List Nat
  | .skip => []
  | .seq a b => writes a ++ writes b
  | .const d _ => [d]
  | .op d _ _ => [d]
  | .sample d _ => [d]
  | .sampleBytes d _ => [d]
  | .ite _ a b => writes a ++ writes b
  | .loop _ _ body => writes body
  | .lookup d _ _ => [d]
  | .insert _ _ _ => []

def inserts : Stmt → List Nat
  | .seq a b => inserts a ++ inserts b
  | .ite _ a b => inserts a ++ inserts b
  | .loop _ _ body => inserts body
  | .insert t _ _ => [t]
  | _ => []

theorem loopR_frame {cond : Nat} {body : View → ProbComp View} {P : View → View → Prop}
    (hrefl : ∀ v, P v v) (htrans : ∀ u v w, P u v → P v w → P u w)
    (hb : ∀ v, ∀ v' ∈ support (body v), P v v') :
    ∀ (k : Nat) (v : View), ∀ v' ∈ support (loopR cond body k v), P v v'
  | 0, v, v', h => by simp [loopR] at h; exact h ▸ hrefl v
  | k + 1, v, v', h => by
    simp only [loopR] at h
    split at h
    · simp only [support_bind, Set.mem_iUnion, exists_prop] at h
      obtain ⟨u, hu, hv'⟩ := h
      exact htrans _ _ _ (hb v u hu) (loopR_frame hrefl htrans hb k u v' hv')
    · simp at h; exact h ▸ hrefl v

theorem execR_frame : ∀ (st : Stmt) (v : View), ∀ v' ∈ support (execR st v),
    (∀ r ∉ writes st, v'.1 r = v.1 r) ∧ (∀ t ∉ inserts st, v'.2 t = v.2 t)
  | .skip, v, v', h => by simp [execR] at h; simp [h]
  | .seq a b, v, v', h => by
    simp only [execR, support_bind, Set.mem_iUnion, exists_prop] at h
    obtain ⟨u, hu, hv'⟩ := h
    have h1 := execR_frame a v u hu
    have h2 := execR_frame b u v' hv'
    refine ⟨fun r hr => ?_, fun t ht => ?_⟩
    · simp only [writes, List.mem_append, not_or] at hr
      rw [h2.1 r hr.2, h1.1 r hr.1]
    · simp only [inserts, List.mem_append, not_or] at ht
      rw [h2.2 t ht.2, h1.2 t ht.1]
  | .const d x, v, v', h => by
    simp [execR] at h; subst h
    exact ⟨fun r hr => by simp [upd, Function.update_of_ne (by simpa [writes] using hr)],
      fun _ _ => rfl⟩
  | .op d o args, v, v', h => by
    simp [execR] at h; subst h
    exact ⟨fun r hr => by simp [upd, Function.update_of_ne (by simpa [writes] using hr)],
      fun _ _ => rfl⟩
  | .sample d b, v, v', h => by
    simp [execR, sampleNat] at h; obtain ⟨x, rfl⟩ := h
    exact ⟨fun r hr => by simp [upd, Function.update_of_ne (by simpa [writes] using hr)],
      fun _ _ => rfl⟩
  | .sampleBytes d k, v, v', h => by
    simp [execR, sampleList] at h; obtain ⟨x, rfl⟩ := h
    exact ⟨fun r hr => by simp [upd, Function.update_of_ne (by simpa [writes] using hr)],
      fun _ _ => rfl⟩
  | .ite c a b, v, v', h => by
    simp only [execR] at h
    split at h
    · have := execR_frame a v v' h
      exact ⟨fun r hr => this.1 r (by simp [writes] at hr; tauto),
        fun t ht => this.2 t (by simp [inserts] at ht; tauto)⟩
    · have := execR_frame b v v' h
      exact ⟨fun r hr => this.1 r (by simp [writes] at hr; tauto),
        fun t ht => this.2 t (by simp [inserts] at ht; tauto)⟩
  | .loop f c body, v, v', h => by
    simp only [execR] at h
    exact loopR_frame (P := fun v v' => (∀ r ∉ writes body, v'.1 r = v.1 r) ∧
        (∀ t ∉ inserts body, v'.2 t = v.2 t))
      (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun u w x h1 h2 => ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr),
        fun t ht => (h2.2 t ht).trans (h1.2 t ht)⟩)
      (fun u u' hu => execR_frame body u u' hu) _ v v' h
  | .lookup d t k, v, v', h => by
    simp [execR] at h; subst h
    exact ⟨fun r hr => by simp [upd, Function.update_of_ne (by simpa [writes] using hr)],
      fun _ _ => rfl⟩
  | .insert t k x, v, v', h => by
    simp [execR] at h; subst h
    exact ⟨fun _ _ => rfl, fun t' ht => by
      simp [ins, Function.update_of_ne (by simpa [inserts] using ht)]⟩

end RsaPss.Proofs.Mach

namespace RsaPss.Proofs.Mach

open PM

theorem detOut_frame {st : Stmt} {w : View} (h : execR st w = pure (detOut st w)) :
    (∀ r ∉ writes st, (detOut st w).1 r = w.1 r) ∧ (∀ t ∉ inserts st, (detOut st w).2 t = w.2 t) :=
  execR_frame st w _ (by rw [h]; simp)

def reads : Stmt → List Nat
  | .skip => []
  | .seq a b => reads a ++ reads b
  | .const _ _ => []
  | .op _ _ args => args
  | .sample _ b => [b]
  | .sampleBytes _ k => [k]
  | .ite c a b => c :: (reads a ++ reads b)
  | .loop f c body => f :: c :: reads body
  | .lookup _ _ k => [k]
  | .insert _ k x => [k, x]

def erase (S : Nat → Bool) (v : View) : View := (fun r => if S r then .num 0 else v.1 r, v.2)

theorem erase_reg {S : Nat → Bool} {v w : View} (h : erase S v = erase S w) {r : Nat}
    (hr : S r = false) : v.1 r = w.1 r := by
  have := congrFun (congrArg Prod.fst h) r
  simpa [erase, hr] using this

theorem erase_tab {S : Nat → Bool} {v w : View} (h : erase S v = erase S w) : v.2 = w.2 := by
  simpa [erase] using congrArg Prod.snd h

theorem erase_upd {S : Nat → Bool} {v w : View} (h : erase S v = erase S w) (d : Nat) (x : Val) :
    erase S (upd v d x) = erase S (upd w d x) := by
  refine Prod.ext (funext fun r => ?_) (by simpa [erase, upd] using erase_tab h)
  simp only [erase, upd, Function.update_apply]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact erase_reg h (by simpa using h1)

theorem erase_ins {S : Nat → Bool} {v w : View} (h : erase S v = erase S w) (t : Nat)
    (k x : List UInt8) : erase S (ins v t k x) = erase S (ins w t k x) := by
  refine Prod.ext ?_ ?_
  · simpa [erase, ins] using congrArg Prod.fst h
  · simp only [erase, ins, erase_tab h]

theorem erase_erase (S : Nat → Bool) (v : View) : erase S (erase S v) = erase S v := by
  refine Prod.ext (funext fun r => ?_) rfl
  simp only [erase]; split_ifs <;> rfl

theorem erase_erase_of_le {S S' : Nat → Bool} (hS : ∀ r, S r → S' r) (v : View) :
    erase S' (erase S v) = erase S' v := by
  refine Prod.ext (funext fun r => ?_) rfl
  simp only [erase]
  by_cases h' : S' r
  · simp [h']
  · have : S r = false := by
      cases h : S r
      · rfl
      · exact absurd (hS r h) h'
    simp [h', this]

theorem loopR_erase {S : Nat → Bool} {cond : Nat} {body : View → ProbComp View}
    (hc : S cond = false)
    (hb : ∀ v w, erase S v = erase S w → erase S <$> body v = erase S <$> body w) :
    ∀ (k : Nat) (v w : View), erase S v = erase S w →
      erase S <$> loopR cond body k v = erase S <$> loopR cond body k w
  | 0, v, w, h => by simp only [loopR, map_pure, h]
  | k + 1, v, w, h => by
    simp only [loopR, erase_reg h hc]
    split
    · have ih : ∀ u, erase S <$> loopR cond body k u =
          erase S <$> loopR cond body k (erase S u) :=
        fun u => loopR_erase hc hb k u _ (erase_erase S u).symm
      have key : ∀ u, (body u >>= fun a => erase S <$> loopR cond body k a) =
          (erase S <$> body u) >>= fun a => erase S <$> loopR cond body k a := by
        intro u; rw [bind_map_left]; exact bind_congr fun a => ih a
      rw [map_bind, map_bind, key v, key w, hb v w h]
    · simp [h]

theorem execR_erase (S : Nat → Bool) :
    ∀ (st : Stmt), (∀ r ∈ reads st, S r = false) → ∀ v w, erase S v = erase S w →
      erase S <$> execR st v = erase S <$> execR st w
  | .skip, _, v, w, h => by simp only [execR, map_pure, h]
  | .seq a b, hr, v, w, h => by
    have ha := execR_erase S a (fun r h' => hr r (by simp [reads, h']))
    have hb := execR_erase S b (fun r h' => hr r (by simp [reads, h']))
    have ih : ∀ u, erase S <$> execR b u = erase S <$> execR b (erase S u) :=
      fun u => hb u _ (erase_erase S u).symm
    have key : ∀ u, (execR a u >>= fun x => erase S <$> execR b x) =
        (erase S <$> execR a u) >>= fun x => erase S <$> execR b x := by
      intro u; rw [bind_map_left]; exact bind_congr fun x => ih x
    simp only [execR, map_bind]
    rw [key v, key w, ha v w h]
  | .const d x, _, v, w, h => by simp [execR, erase_upd h]
  | .op d o args, hr, v, w, h => by
    have : args.map v.1 = args.map w.1 :=
      List.map_congr_left fun r h' => erase_reg h (hr r (by simpa [reads] using h'))
    simp [execR, this, erase_upd h]
  | .sample d b, hr, v, w, h => by
    simp [execR, erase_reg h (hr b (by simp [reads])), erase_upd h]
  | .sampleBytes d k, hr, v, w, h => by
    simp [execR, erase_reg h (hr k (by simp [reads])), erase_upd h]
  | .ite c a b, hr, v, w, h => by
    simp only [execR, erase_reg h (hr c (by simp [reads]))]
    split
    · exact execR_erase S a (fun r h' => hr r (by simp [reads, h'])) v w h
    · exact execR_erase S b (fun r h' => hr r (by simp [reads, h'])) v w h
  | .loop f c body, hr, v, w, h => by
    simp only [execR, erase_reg h (hr f (by simp [reads]))]
    exact loopR_erase (hr c (by simp [reads]))
      (execR_erase S body (fun r h' => hr r (by simp [reads, h']))) _ v w h
  | .lookup d t k, hr, v, w, h => by
    simp [execR, erase_reg h (hr k (by simp [reads])), erase_tab h, erase_upd h]
  | .insert t k x, hr, v, w, h => by
    simp only [execR, erase_reg h (hr k (by simp [reads])), erase_reg h (hr x (by simp [reads])),
      map_pure, erase_ins h]

theorem execR_erase' {S : Nat → Bool} {st : Stmt} (hr : ∀ r ∈ reads st, S r = false) (v : View) :
    erase S <$> execR st v = erase S <$> execR st (erase S v) :=
  execR_erase S st hr v _ (erase_erase S v).symm

abbrev MView := (Nat → Val) × (Nat → List UInt8 → Option (List UInt8))

def view (s : State) : MView := (s.regs, s.tables)

def loopM (cond : Nat) (body : MView → ProbComp MView) : Nat → MView → ProbComp MView
  | 0, v => pure v
  | k + 1, v => if v.1 cond ≠ .num 0 then body v >>= loopM cond body k else pure v

def execM : Stmt → MView → ProbComp MView
  | .skip, v => pure v
  | .seq a b, v => execM a v >>= execM b
  | .const d x, v => pure (Function.update v.1 d x, v.2)
  | .op d o args, v => pure (Function.update v.1 d (o.eval (args.map v.1)), v.2)
  | .sample d b, v => (fun x => (Function.update v.1 d (.num x), v.2)) <$> sampleNat (v.1 b).toNat
  | .sampleBytes d k, v =>
    (fun u => (Function.update v.1 d (.bytes u), v.2)) <$> sampleList (v.1 k).toNat
  | .ite c a b, v => if v.1 c ≠ .num 0 then execM a v else execM b v
  | .loop f c body, v => loopM c (execM body) (v.1 f).toNat v
  | .lookup d t k, v =>
    pure (Function.update v.1 d ((v.2 t (v.1 k).toBytes).elim (.num 0) .bytes), v.2)
  | .insert t k x, v => pure (v.1, Function.update v.2 t fun k' =>
      (v.2 t k').or (if k' = (v.1 k).toBytes then some (v.1 x).toBytes else none))

theorem mapM_read_run (args : List Nat) (s : State) :
    (args.mapM PM.read).run s = pure (args.map s.regs, s) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp [List.mapM_cons, PM.read, ih]

theorem loopAux_view (cond : Nat) (body : M Unit) (bodyR : MView → ProbComp MView)
    (hb : ∀ s, (fun p => view p.2) <$> body.run s = bodyR (view s)) :
    ∀ (k : Nat) (s : State),
      (fun p => view p.2) <$> (loopAux cond body k).run s = loopM cond bodyR k (view s)
  | 0, s => by simp [loopAux, loopM]
  | k + 1, s => by
    by_cases hc : s.regs cond = .num 0
    · simp [loopAux, loopM, PM.pay, PM.read, hc, view]
    · rw [show (loopAux cond body (k + 1)).run s = body.run { s with cost := s.cost + 1 } >>=
          fun p => (loopAux cond body k).run p.2 by simp [loopAux, PM.pay, PM.read, hc]]
      have h : (fun p => view p.2) <$> body.run { s with cost := s.cost + 1 } =
          bodyR (view s) := hb _
      have hl : loopM cond bodyR (k + 1) (view s) = bodyR (view s) >>= loopM cond bodyR k := by
        simp [loopM, view, hc]
      rw [map_bind, hl, ← h, bind_map_left]
      congr 1; funext p
      exact loopAux_view cond body bodyR hb k p.2

theorem exec_view : ∀ (st : Stmt) (s : State),
    (fun p => view p.2) <$> (exec st).run s = execM st (view s)
  | .skip, s => by simp [exec, execM, PM.pay, view]
  | .seq a b, s => by
    simp only [exec, execM, StateT.run_bind, map_bind]
    rw [← exec_view a, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun p => ?_
    simp only [Function.comp_apply, pure_bind]
    exact exec_view b p.2
  | .const d x, s => by simp [exec, execM, PM.pay, PM.emit, PM.write, view]
  | .op d o args, s => by
    simp [exec, execM, PM.pay, PM.emit, PM.write, view, StateT.run_bind,
      mapM_read_run]
  | .sample d b, s => by
    simp [exec, execM, sampleNat, PM.pay, PM.emit, PM.write, PM.read, view]
  | .sampleBytes d k, s => by
    simp [exec, execM, sampleList, PM.pay, PM.emit, PM.write, PM.read, view]
    rfl
  | .ite c a b, s => by
    simp only [exec, execM, PM.pay, PM.read, StateT.run_bind, StateT.run_modify, StateT.run_get,
      pure_bind]
    by_cases hc : s.regs c = .num 0
    · simpa [hc, view] using exec_view b _
    · simpa [hc, view] using exec_view a _
  | .loop f c body, s => by
    simp only [exec, execM, PM.pay, PM.read, StateT.run_bind, StateT.run_modify, StateT.run_get,
      pure_bind]
    exact loopAux_view c (exec body) (execM body) (exec_view body) _ _
  | .lookup d t k, s => by
    simp [exec, execM, PM.pay, PM.emit, PM.write, PM.read, view]
  | .insert t k x, s => by
    simp [exec, execM, PM.pay, PM.read, view]; rfl

def listMap (l : List (List UInt8 × List UInt8)) (k : List UInt8) : Option (List UInt8) :=
  (l.find? (·.1 = k)).map (·.2)

def toMap (v : View) : MView := (v.1, fun i => listMap (v.2 i))

@[simp] theorem listMap_nil : listMap [] = fun _ => none := rfl

theorem listMap_append_single (l : List (List UInt8 × List UInt8)) (k x : List UInt8) :
    listMap (l ++ [(k, x)]) = fun k' => (listMap l k').or (if k' = k then some x else none) := by
  funext k'
  simp only [listMap, List.find?_append]
  cases h : l.find? (·.1 = k') with
  | some p => simp
  | none => by_cases hk : k = k' <;> simp [hk, eq_comm]

theorem findVal_listMap (l : List (List UInt8 × List UInt8)) (k : List UInt8) :
    (listMap l k).elim (.num 0) .bytes = findVal l k := by
  simp only [listMap, findVal]
  cases l.find? (·.1 = k) <;> rfl

theorem loopM_toMap {cond : Nat} {bodyR : View → ProbComp View} {bodyM : MView → ProbComp MView}
    (hb : ∀ v, bodyM (toMap v) = toMap <$> bodyR v) :
    ∀ k v, loopM cond bodyM k (toMap v) = toMap <$> loopR cond bodyR k v
  | 0, v => by simp [loopM, loopR]
  | k + 1, v => by
    by_cases hc : v.1 cond = .num 0
    · simp [loopM, loopR, toMap, hc]
    · simp only [loopM, loopR, toMap, hc, ne_eq, not_false_eq_true, if_true]
      rw [show (v.1, fun i => listMap (v.2 i)) = toMap v from rfl, hb, bind_map_left, map_bind]
      exact bind_congr fun w => loopM_toMap hb k w

theorem execM_toMap : ∀ (st : Stmt) (v : View), execM st (toMap v) = toMap <$> execR st v
  | .skip, v => by simp [execM, execR]
  | .seq a b, v => by
    simp only [execM, execR, execM_toMap a, bind_map_left, map_bind]
    exact bind_congr fun w => execM_toMap b w
  | .const d x, v => by simp [execM, execR, toMap, upd]
  | .op d o args, v => by simp [execM, execR, toMap, upd]
  | .sample d b, v => by simp [execM, execR, toMap, upd, Functor.map_map]
  | .sampleBytes d k, v => by simp [execM, execR, toMap, upd, Functor.map_map]
  | .ite c a b, v => by
    by_cases hc : v.1 c = .num 0
    · simpa [execM, execR, toMap, hc] using execM_toMap b v
    · simpa [execM, execR, toMap, hc] using execM_toMap a v
  | .loop f c body, v => by
    simp only [execM, execR]
    exact loopM_toMap (execM_toMap body) _ v
  | .lookup d t k, v => by simp [execM, execR, toMap, upd, findVal_listMap]
  | .insert t k x, v => by
    simp only [execM, execR, toMap, ins, map_pure]
    congr 2
    funext i
    by_cases hi : i = t
    · subst hi
      simp only [Function.update_self, listMap_append_single]
      funext k'
      congr 1
    · simp [Function.update_of_ne hi]

end RsaPss.Proofs.Mach
