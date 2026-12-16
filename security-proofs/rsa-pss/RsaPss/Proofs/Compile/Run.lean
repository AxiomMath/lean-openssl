module

public import RsaPss.Proofs.Compile.Stmt

@[expose] public section

open OracleSpec OracleComp

namespace RsaPss.Proofs.Compile

open Machine Machine.Lib

def coinH : Stmt := seqs [.const tmp (.num 1), .op tmp .add [0, tmp], .sample 0 tmp]

def wrap (st : Stmt) : Stmt :=
  seqs [.const tmp (.bytes []), .op 4 .append [0, tmp], st, .const tmp (.bytes []),
    .op 0 .append [5, tmp]]

def mainS (p : PM.Prog) : Stmt :=
  seqs [.const tmp (.num 0), .op 3 .add [2, tmp], .op 2 .add [1, tmp], .op 1 .add [0, tmp],
    compile p.setup, .call [1, 2] [4, 5], compile p.finish, .const tmp (.num 0),
    .op 0 .add [6, tmp]]

def compileProg (p : PM.Prog) : Prog where
  handlers := [coinH, wrap (compile p.hash), wrap (compile p.sign)]
  main := mainS p

def hashO (L : Nat) : QueryImpl (List UInt8 →ₒ Vector UInt8 L) (OracleComp Oracles) := fun x => do
  let a ← bytesOracle 1 x
  return Vector.ofFn fun i => a.getD i 0

def forgerImpl (L : Nat) : QueryImpl (ForgerOracles L) (OracleComp Oracles) :=
  (coins + hashO L) + bytesOracle 2

def toMachineAdversary {L : Nat} (forger : Forger L) : Adversary := fun pk => do
  let (msg, sig) ← simulateQ (forgerImpl L)
    (forger ⟨(pk.getD 0 (.num 0)).toNat, (pk.getD 1 (.num 0)).toNat⟩)
  return [.bytes msg, .bytes sig]

def HInv (s : State) (sp : PM.State) : Prop :=
  SimRel sp s ∧ s.cost ≤ sp.cost + 8 * s.io ∧ sp.io ≤ s.io

theorem run_answer (hs : List Stmt) (q : Nat × Val) (s : State) :
    (answer hs q).run s = (fun p : Unit × State => (p.2.regs 0, p.2)) <$>
      (exec (fun _ => pure []) (hs.getD q.1 .skip)).run
        ({ s with io := s.io + q.2.size + 1 }.set 0 q.2) := by
  simp [answer, Machine.write, run_read, StateT.run_bind, map_eq_bind_pure_comp, State.set]

theorem prun_answer (st : PM.Stmt) (X : List UInt8) (sp : PM.State) :
    (PM.answer st X).run sp = (fun p : Unit × PM.State => ((p.2.regs 4).toBytes,
      PM.State.mk p.2.regs p.2.tables (p.2.cost + (2 * (p.2.regs 4).size + 2)) p.2.io)) <$>
      (PM.exec st).run (PM.State.mk (Function.update sp.regs 3 (.bytes X)) sp.tables sp.cost
        (sp.io + X.length)) := by
  simp [PM.answer, PM.write, prun_read, prun_pay, StateT.run_bind, map_eq_bind_pure_comp]

theorem answer_coupled {st : PM.Stmt} (hw : wf st = true) {hs : List Stmt} {i : Nat}
    (hi : hs.getD i .skip = wrap (compile st)) (X : List UInt8) {s : State} {sp : PM.State}
    (h : HInv s sp) :
    Coupled ((answer hs (i, .bytes X)).run s) ((PM.answer st X).run sp)
      (fun a b => a.1.toBytes = b.1 ∧ HInv a.2 b.2) := by
  rw [run_answer, prun_answer, hi]
  simp only [wrap, tmp, R]
  rw [run_seqs_cons (List.cons_ne_nil _ _) ((wp_const (Q := fun x => x = _) rfl) _),
    run_seqs_cons (List.cons_ne_nil _ _) ((wp_op (Q := fun x => x = _) rfl) _), seqs_cons_cons,
    run_seq,
    ← bind_pure ((PM.exec st).run _)]
  rw [map_bind, map_bind]
  refine (exec_coupled _ st hw _ _ ?_).bind fun a b hab => ?_
  · refine ⟨fun r hr => ?_, fun t k => ?_, fun t k => ?_⟩
    · by_cases hr3 : r = 3
      · subst hr3; msimp; try simp
      · simp only [R] at hr
        msimp
        try simp only [Function.update_of_ne hr3]
        exact h.1.regs r (by simp only [R]; omega)
    · msimp; exact h.1.vals t k
    · msimp; exact h.1.marks t k
  · obtain ⟨hS, hc, hio, hio'⟩ := hab
    have hw2 : WP (seqs [.const (400 + 1) (.bytes []), .op 0 .append [5, 400 + 1]]) a.2 fun a' =>
        a'.regs 0 = .bytes (b.2.regs 4).toBytes ∧
        HInv a' (PM.State.mk b.2.regs b.2.tables (b.2.cost + (2 * (b.2.regs 4).size + 2))
          b.2.io) := by
      cstep; cstep
      rw [hS.regs 4 (by simp [R])]
      msimp_at
      refine ⟨by simp, ⟨fun r hr => ?_, fun t k => ?_, fun t k => ?_⟩, ?_, ?_⟩
      · simp only [R] at hr; msimp; exact hS.regs r (by simp only [R]; omega)
      · msimp; exact hS.vals t k
      · msimp; exact hS.marks t k
      · msimp
        try simp only [State.set_io, State.paid_io, State.set_cost, State.paid_cost] at hc hio
        have := length_toBytes_le (toV (b.2.regs 4))
        simp only [linear, List.sum_cons, List.sum_nil, size_bytes, List.length_append,
          List.length_nil, size_toV, toBytes_toV, toBytes_bytes, List.append_nil] at hc hio this ⊢
        have h2 := h.2.1
        omega
      · simp only [State.set_io, State.paid_io] at hio hio' ⊢
        have h3 := h.2.2
        simp only [size_bytes] at hio
        omega
    obtain ⟨a', h1, h2, h3⟩ := hw2 (fun _ => pure [])
    rw [h1]
    simp only [map_pure]
    exact Coupled.pure' ⟨by rw [h2]; rfl, h3⟩

theorem coupled_unif {β γ : Type} {k n : Nat} (hk : k = n) {f : Fin (k + 1) → β}
    {g : Fin (n + 1) → γ} {T : β → γ → Prop}
    (h : ∀ x : Fin (n + 1), T (f (Fin.cast (by omega) x)) (g x)) :
    Coupled (f <$> ($[0..k] : ProbComp _)) (g <$> ($[0..n] : ProbComp _)) T := by
  subst hk
  exact Coupled.map_map h

theorem size_add_le' (n : Nat) : (Val.num (n + 1)).size ≤ (Val.num n).size + 1 := by
  apply size_le_of_lt
  have := lt_of_size_le (le_refl (Val.num n).size)
  rw [Nat.pow_succ]
  omega

theorem coins_coupled {hs : List Stmt} (hi : hs.getD 0 .skip = coinH) (n : Nat) {s : State}
    {sp : PM.State} (h : HInv s sp) :
    Coupled ((simulateQ (answer hs) (coins n)).run s)
      ((QueryImpl.ofLift unifSpec PM.M n).run sp) (fun a b => a.1 = b.1 ∧ HInv a.2 b.2) := by
  have hp : (QueryImpl.ofLift unifSpec PM.M n).run sp =
      (fun x => (x, sp)) <$> ($[0..n] : ProbComp (Fin (n + 1))) := by
    simp [QueryImpl.ofLift_apply, OracleComp.liftM_run_StateT]
    rfl
  rw [hp]
  simp [coins, StateT.run_bind]
  rw [run_answer, hi]
  simp only [coinH, tmp, R]
  rw [run_seqs_cons (List.cons_ne_nil _ _) ((wp_const (Q := fun x => x = _) rfl) _),
    run_seqs_cons (List.cons_ne_nil _ _) ((wp_op (Q := fun x => x = _) rfl) _), seqs_one,
    run_sample]
  simp only [Functor.map_map]
  msimp
  refine coupled_unif (by simp) fun x => ⟨?_, ⟨fun r hr => ?_, fun t k => ?_, fun t k => ?_⟩, ?_, ?_⟩
  · apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
  · simp only [R] at hr
    msimp
    exact h.1.regs r (by simp only [R]; omega)
  · msimp; exact h.1.vals t k
  · msimp; exact h.1.marks t k
  · simp only [Fin.coe_cast]
    msimp
    have h1 : (Val.num (n + 1)).size ≤ (Val.num n).size + 1 := size_add_le' n
    have h2 : (Val.num x.val).size ≤ (Val.num (n + 1)).size :=
      size_num_mono (by have := x.isLt; omega)
    have := h.2.1
    simp only [linear, List.sum_cons, List.sum_nil, size_num_one, toNat_num] at h1 h2 ⊢
    omega
  · msimp
    have := h.2.2
    omega

theorem query_coupled {L : Nat} (p : PM.Prog) (hh : wf p.hash = true) (hs : wf p.sign = true)
    (q : (ForgerOracles L).Domain) {s : State} {sp : PM.State} (h : HInv s sp) :
    Coupled ((simulateQ (answer (compileProg p).handlers) (forgerImpl L q)).run s)
      ((PM.handlers L p q).run sp) (fun a b => a.1 = b.1 ∧ HInv a.2 b.2) := by
  rcases q with (n | X) | M
  · exact coins_coupled rfl n h
  · show Coupled ((simulateQ (answer (compileProg p).handlers) (hashO L X)).run s)
      ((PM.answer p.hash X >>= fun a => pure (Vector.ofFn fun i : Fin L => a.getD i 0)).run sp) _
    simp [hashO, bytesOracle, StateT.run_bind, map_eq_bind_pure_comp]
    refine (answer_coupled hh rfl X h).bind fun a b hab => Coupled.pure' ⟨?_, hab.2⟩
    simp [hab.1]
  · show Coupled ((simulateQ (answer (compileProg p).handlers) (bytesOracle 2 M)).run s) ((PM.answer p.sign M).run sp) _
    simp [bytesOracle, StateT.run_bind, map_eq_bind_pure_comp]
    rw [← bind_pure ((PM.answer p.sign M).run sp)]
    exact (answer_coupled hs rfl M h).bind fun a b hab => Coupled.pure' ⟨hab.1, hab.2⟩

end RsaPss.Proofs.Compile
