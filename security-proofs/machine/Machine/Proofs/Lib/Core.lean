module

public import Machine

@[expose] public section

namespace Machine.Lib

open OracleComp

def _root_.Machine.State.set (s : State) (r : Nat) (v : Val) : State :=
  { s with regs := Function.update s.regs r v }

def _root_.Machine.State.paid (s : State) (c : Nat) : State := { s with cost := s.cost + c }

@[simp] theorem _root_.Machine.State.set_regs (s : State) (r : Nat) (v : Val) :
    (s.set r v).regs = Function.update s.regs r v := rfl
@[simp] theorem _root_.Machine.State.set_tables (s : State) (r : Nat) (v : Val) :
    (s.set r v).tables = s.tables := rfl
@[simp] theorem _root_.Machine.State.set_io (s : State) (r : Nat) (v : Val) :
    (s.set r v).io = s.io := rfl
@[simp] theorem _root_.Machine.State.set_cost (s : State) (r : Nat) (v : Val) :
    (s.set r v).cost = s.cost := rfl
@[simp] theorem _root_.Machine.State.set_calls (s : State) (r : Nat) (v : Val) :
    (s.set r v).calls = s.calls := rfl
@[simp] theorem _root_.Machine.State.paid_regs (s : State) (c : Nat) : (s.paid c).regs = s.regs :=
    rfl
@[simp] theorem _root_.Machine.State.paid_tables (s : State) (c : Nat) :
    (s.paid c).tables = s.tables := rfl
@[simp] theorem _root_.Machine.State.paid_io (s : State) (c : Nat) : (s.paid c).io = s.io := rfl
@[simp] theorem _root_.Machine.State.paid_cost (s : State) (c : Nat) :
    (s.paid c).cost = s.cost + c := rfl
@[simp] theorem _root_.Machine.State.paid_calls (s : State) (c : Nat) :
    (s.paid c).calls = s.calls := rfl

@[simp] theorem _root_.Machine.State.paid_zero (s : State) : s.paid 0 = s := rfl

def WPM (m : M Unit) (s : State) (Q : State → Prop) : Prop :=
  ∃ s', m.run s = pure ((), s') ∧ Q s'

def WP (st : Stmt) (s : State) (Q : State → Prop) : Prop :=
  ∀ adv, WPM (exec adv st) s Q

theorem WPM.mono {m : M Unit} {s : State} {Q Q' : State → Prop} (h : WPM m s Q)
    (hQ : ∀ s', Q s' → Q' s') : WPM m s Q' := by
  obtain ⟨s', h1, h2⟩ := h
  exact ⟨s', h1, hQ s' h2⟩

theorem WP.mono {st : Stmt} {s : State} {Q Q' : State → Prop} (h : WP st s Q)
    (hQ : ∀ s', Q s' → Q' s') : WP st s Q' := fun adv => (h adv).mono hQ

theorem WPM.bind {m : M Unit} {k : M Unit} {s : State} {Q : State → Prop}
    (h : WPM m s (fun s₁ => WPM k s₁ Q)) : WPM (m >>= fun _ => k) s Q := by
  obtain ⟨s₁, h1, s₂, h2, hQ⟩ := h
  refine ⟨s₂, ?_, hQ⟩
  rw [StateT.run_bind, h1, pure_bind]
  exact h2

theorem WPM.pure {s : State} {Q : State → Prop} (h : Q s) : WPM (Pure.pure ()) s Q :=
  ⟨s, rfl, h⟩

theorem WPM.pay {c : Nat} {s : State} {Q : State → Prop} (h : Q (s.paid c)) :
    WPM (Machine.pay c) s Q := ⟨s.paid c, rfl, h⟩

theorem WPM.write {r : Nat} {v : Val} {s : State} {Q : State → Prop} (h : Q (s.set r v)) :
    WPM (Machine.write r v) s Q := ⟨s.set r v, rfl, h⟩

theorem mapM_read_run (args : List Nat) (s : State) :
    (args.mapM read).run s = (Pure.pure (args.map s.regs, s) : ProbComp _) := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons, List.map_cons, StateT.run_bind, StateT.run_pure]
    have : (read a).run s = (Pure.pure (s.regs a, s) : ProbComp _) := rfl
    rw [this, pure_bind, ih]
    simp

theorem wp_skip {s : State} {Q : State → Prop} (h : Q (s.paid 1)) : WP .skip s Q :=
  fun _ => WPM.pay h

theorem wp_seq {a b : Stmt} {s : State} {Q : State → Prop} (h : WP a s (fun s₁ => WP b s₁ Q)) :
    WP (.seq a b) s Q := fun adv => WPM.bind ((h adv).mono fun _ h₁ => h₁ adv)

theorem wp_const {d : Nat} {v : Val} {s : State} {Q : State → Prop}
    (h : Q ((s.paid (linear [] v.size)).set d v)) : WP (.const d v) s Q :=
  fun _ => ⟨_, rfl, h⟩

theorem wp_op {d : Nat} {o : Op} {args : List Nat} {s : State} {Q : State → Prop}
    (h : Q ((s.paid (o.price ((args.map s.regs).map Val.size) (o.eval (args.map s.regs)).size)).set
      d (o.eval (args.map s.regs)))) : WP (.op d o args) s Q := by
  intro adv
  refine ⟨_, ?_, h⟩
  simp only [exec, StateT.run_bind, mapM_read_run, pure_bind, emit]
  rfl

theorem wp_ite {c : Nat} {yes no : Stmt} {s : State} {Q : State → Prop}
    (hy : s.regs c ≠ .num 0 → WP yes (s.paid 1) Q)
    (hn : s.regs c = .num 0 → WP no (s.paid 1) Q) : WP (.ite c yes no) s Q := by
  intro adv
  by_cases hc : s.regs c = .num 0
  · obtain ⟨s', h1, h2⟩ := hn hc adv
    refine ⟨s', ?_, h2⟩
    simp only [exec, StateT.run_bind]
    change (Machine.pay 1 >>= fun _ => read c >>= fun v =>
      if v ≠ .num 0 then exec adv yes else exec adv no).run s = _ at *
    simp only [StateT.run_bind]
    change (Pure.pure ((), s.paid 1) : ProbComp _) >>= _ = _
    rw [pure_bind]
    change (if s.regs c ≠ .num 0 then exec adv yes else exec adv no).run (s.paid 1) = _
    rw [if_neg (by simpa using hc)]
    exact h1
  · obtain ⟨s', h1, h2⟩ := hy hc adv
    refine ⟨s', ?_, h2⟩
    change (Machine.pay 1 >>= fun _ => read c >>= fun v =>
      if v ≠ .num 0 then exec adv yes else exec adv no).run s = _
    simp only [StateT.run_bind]
    change (Pure.pure ((), s.paid 1) : ProbComp _) >>= _ = _
    rw [pure_bind]
    change (if s.regs c ≠ .num 0 then exec adv yes else exec adv no).run (s.paid 1) = _
    rw [if_pos hc]
    exact h1

theorem wpm_loopAux {cond : Nat} {body : M Unit} {Q : State → Prop} (I : Nat → State → Prop)
    (h0 : ∀ s, I 0 s → Q s)
    (hstop : ∀ k s, I (k + 1) s → s.regs cond = .num 0 → Q (s.paid 1))
    (hstep : ∀ k s, I (k + 1) s → s.regs cond ≠ .num 0 → WPM body (s.paid 1) (I k)) :
    ∀ k s, I k s → WPM (loopAux cond body k) s Q
  | 0, s, h => ⟨s, rfl, h0 s h⟩
  | k + 1, s, h => by
    by_cases hc : s.regs cond = .num 0
    · refine ⟨s.paid 1, ?_, hstop k s h hc⟩
      change (Machine.pay 1 >>= fun _ => read cond >>= fun v =>
        if v ≠ .num 0 then (body >>= fun _ => loopAux cond body k) else Pure.pure ()).run s = _
      simp only [StateT.run_bind]
      change (Pure.pure ((), s.paid 1) : ProbComp _) >>= _ = _
      rw [pure_bind]
      change (if s.regs cond ≠ .num 0 then (body >>= fun _ => loopAux cond body k)
        else Pure.pure ()).run (s.paid 1) = _
      rw [if_neg (by simpa using hc)]
      rfl
    · obtain ⟨s₁, h1, hI⟩ := hstep k s h hc
      obtain ⟨s', h2, hQ⟩ := wpm_loopAux I h0 hstop hstep k s₁ hI
      refine ⟨s', ?_, hQ⟩
      change (Machine.pay 1 >>= fun _ => read cond >>= fun v =>
        if v ≠ .num 0 then (body >>= fun _ => loopAux cond body k) else Pure.pure ()).run s = _
      simp only [StateT.run_bind]
      change (Pure.pure ((), s.paid 1) : ProbComp _) >>= _ = _
      rw [pure_bind]
      change (if s.regs cond ≠ .num 0 then (body >>= fun _ => loopAux cond body k)
        else Pure.pure ()).run (s.paid 1) = _
      rw [if_pos hc, StateT.run_bind, h1, pure_bind]
      exact h2

theorem wp_loop {fuel cond : Nat} {body : Stmt} {s : State} {Q : State → Prop}
    (I : Nat → State → Prop) (hI : I (s.regs fuel).toNat (s.paid 1))
    (h0 : ∀ s, I 0 s → Q s)
    (hstop : ∀ k s, I (k + 1) s → s.regs cond = .num 0 → Q (s.paid 1))
    (hstep : ∀ k s, I (k + 1) s → s.regs cond ≠ .num 0 → WP body (s.paid 1) (I k)) :
    WP (.loop fuel cond body) s Q := by
  intro adv
  obtain ⟨s', h1, h2⟩ := wpm_loopAux (body := exec adv body) I h0 hstop
    (fun k s h hc => hstep k s h hc adv) _ _ hI
  refine ⟨s', ?_, h2⟩
  change (Machine.pay 1 >>= fun _ => read fuel >>= fun v =>
    loopAux cond (exec adv body) v.toNat).run s = _
  simp only [StateT.run_bind]
  change (Pure.pure ((), s.paid 1) : ProbComp _) >>= _ = _
  rw [pure_bind]
  exact h1

structure Post (tmp : Nat) (outs : List (Nat × Val)) (bound : Nat) (s s' : State) : Prop where
  regs : ∀ r < tmp, r ∉ outs.map Prod.fst → s'.regs r = s.regs r
  tables : s'.tables = s.tables
  io : s'.io = s.io
  out : ∀ p ∈ outs, s'.regs p.1 = p.2
  cost : s'.cost ≤ s.cost + bound

def Computes (st : Stmt) (tmp : Nat) (outs : List (Nat × Val)) (bound : Nat) (s : State) : Prop :=
  WP st s (Post tmp outs bound s)

theorem Post.one {tmp dst bound : Nat} {v : Val} {s s' : State}
    (hregs : ∀ q < tmp, q ≠ dst → s'.regs q = s.regs q) (htab : s'.tables = s.tables)
    (hio : s'.io = s.io) (hout : s'.regs dst = v) (hcost : s'.cost ≤ s.cost + bound) :
    Post tmp [(dst, v)] bound s s' :=
  ⟨fun q hq hq' => hregs q hq (by simpa using hq'), htab, hio, by simpa using hout, hcost⟩

theorem Post.reg {T d b : Nat} {v : Val} {s s' : State} (h : Post T [(d, v)] b s s') :
    ∀ r < T, r ≠ d → s'.regs r = s.regs r :=
  fun r hr hne => h.regs r hr (by simpa using hne)

theorem Post.val {T d b : Nat} {v : Val} {s s' : State} (h : Post T [(d, v)] b s s') :
    s'.regs d = v := h.out (d, v) (by simp)

theorem Computes.wp {st : Stmt} {tmp : Nat} {outs : List (Nat × Val)} {bound : Nat} {s : State}
    {Q : State → Prop} (h : Computes st tmp outs bound s) (hQ : ∀ s', Post tmp outs bound s s' →
        Q s') :
    WP st s Q := WP.mono h hQ

theorem Computes.mono {st : Stmt} {tmp : Nat} {outs : List (Nat × Val)} {b b' : Nat} {s : State}
    (h : Computes st tmp outs b s) (hb : b ≤ b') : Computes st tmp outs b' s :=
  WP.mono h fun _ h' => { h' with cost := le_trans h'.cost (by omega) }

def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)

theorem seqs_cons_cons (a b : Stmt) (rest : List Stmt) :
    seqs (a :: b :: rest) = .seq a (seqs (b :: rest)) := rfl

theorem seqs_one (a : Stmt) : seqs [a] = a := rfl

attribute [irreducible] seqs

theorem wp_seqs_cons {a : Stmt} {rest : List Stmt} (hr : rest ≠ []) {s : State}
    {Q : State → Prop} (h : WP a s (fun s₁ => WP (seqs rest) s₁ Q)) :
    WP (seqs (a :: rest)) s Q := by
  match rest, hr with
  | _ :: _, _ => rw [seqs_cons_cons]; exact wp_seq h

theorem wp_seqs_one {a : Stmt} {s : State} {Q : State → Prop} (h : WP a s Q) :
    WP (seqs [a]) s Q := by rw [seqs_one]; exact h

theorem wp_call {st : Stmt} {rest : List Stmt} (hr : rest ≠ []) {T b : Nat}
    {outs : List (Nat × Val)} {s : State} {Q : State → Prop} (h : Computes st T outs b s)
    (k : ∀ s', Post T outs b s s' → WP (seqs rest) s' Q) : WP (seqs (st :: rest)) s Q :=
  wp_seqs_cons hr (h.wp k)

theorem run_seqs_cons {adv : List Val → M (List Val)} {a : Stmt} {rest : List Stmt}
    (hr : rest ≠ []) {s s₁ : State} (h : WPM (exec adv a) s (· = s₁)) :
    (exec adv (seqs (a :: rest))).run s = (exec adv (seqs rest)).run s₁ := by
  obtain ⟨s', h1, rfl⟩ := h
  match rest, hr with
  | _ :: _, _ =>
    rw [seqs_cons_cons]
    change (exec adv a >>= fun _ => exec adv _).run s = _
    rw [StateT.run_bind, h1, pure_bind]

macro "mstep" : tactic => `(tactic| (
  try beta_reduce
  first
  | refine wp_seqs_one (wp_op ?_)
  | refine wp_seqs_one (wp_const ?_)
  | refine wp_seqs_one (wp_skip ?_)
  | refine wp_seqs_cons (List.cons_ne_nil _ _) (wp_op ?_)
  | refine wp_seqs_cons (List.cons_ne_nil _ _) (wp_const ?_)
  | refine wp_seqs_cons (List.cons_ne_nil _ _) (wp_skip ?_)
  | refine wp_op ?_
  | refine wp_const ?_
  | refine wp_skip ?_))

macro "msimp" : tactic => `(tactic| simp (disch := omega) only [State.paid_regs, State.set_regs,
  State.paid_tables, State.set_tables, State.paid_io, State.set_io, State.paid_cost,
  State.set_cost, Function.update_self, Function.update_of_ne, List.map, Op.eval, Op.price])

end Machine.Lib
