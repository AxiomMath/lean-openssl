module

public import RsaPss.Proofs.Compile.Defs
public import RsaPss.Proofs.Couple
import RsaPss.Proofs.Machine.Basic
import all CeilDiv

@[expose] public section

open OracleSpec OracleComp

namespace RsaPss.Proofs.Compile

open Machine Machine.Lib

@[simp] theorem toNat_toV (v : PM.Val) : (toV v).toNat = v.toNat := by cases v <;> rfl
@[simp] theorem toBytes_toV (v : PM.Val) : (toV v).toBytes = v.toBytes := by cases v <;> rfl
@[simp] theorem size_toV (v : PM.Val) : (toV v).size = v.size := by
  cases v with
  | num n => simp only [toV, Val.size, PM.Val.size, Spec.ceilDiv]; omega
  | bytes b => rfl
@[simp] theorem toV_num (n : Nat) : toV (.num n) = .num n := rfl
@[simp] theorem toV_bytes (b : List UInt8) : toV (.bytes b) = .bytes b := rfl

theorem toV_injective : Function.Injective toV := by
  intro a b h
  cases a <;> cases b <;> simp_all [toV]

theorem toV_eq_zero (v : PM.Val) : toV v = .num 0 ↔ v = .num 0 := by
  cases v <;> simp [toV]

def Sim (s₀ : State) (sp₀ : PM.State) (s : State) (sp : PM.State) : Prop :=
  SimRel sp s ∧ s.cost + sp₀.cost ≤ s₀.cost + sp.cost ∧ s.io = s₀.io ∧ sp.io = sp₀.io

theorem Sim.trans {s₀ s₁ s₂ : State} {sp₀ sp₁ sp₂ : PM.State} (h₁ : Sim s₀ sp₀ s₁ sp₁)
    (h₂ : Sim s₁ sp₁ s₂ sp₂) : Sim s₀ sp₀ s₂ sp₂ :=
  ⟨h₂.1, by have := h₁.2.1; have := h₂.2.1; omega, h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.trans h₁.2.2.2⟩

theorem sim_write {s s' : State} {sp : PM.State} {d : Nat} {x : PM.Val} {c : Nat}
    (hd : d < R) (h : SimRel sp s)
    (hr : ∀ r < R, r ≠ d → s'.regs (r + 1) = s.regs (r + 1)) (hx : s'.regs (d + 1) = toV x)
    (ht : s'.tables = s.tables) (hio : s'.io = s.io) (hc : s'.cost ≤ s.cost + c) :
    Sim s sp s' { sp with regs := Function.update sp.regs d x, cost := sp.cost + c } := by
  refine ⟨⟨fun r hr' => ?_, fun t k => ?_, fun t k => ?_⟩, by simp only; omega, hio, rfl⟩
  · by_cases hrd : r = d
    · subst hrd; simp [hx]
    · rw [hr r hr' hrd, h.regs r hr']; simp [Function.update_of_ne hrd]
  · rw [ht]; exact h.vals t k
  · rw [ht]; exact h.marks t k

theorem sim_post {s s' : State} {sp : PM.State} {T d b c : Nat} {x : PM.Val} (hT : tmp ≤ T)
    (hd : d < R) (h : SimRel sp s) (hp : Post T [(d + 1, toV x)] b s s') (hb : b ≤ c) :
    Sim s sp s' { sp with regs := Function.update sp.regs d x, cost := sp.cost + c } :=
  sim_write hd h (fun r hr hrd => hp.regs (r + 1) (by simp only [tmp] at hT; omega)
      (by simpa using hrd))
    (hp.out (d + 1, toV x) (by simp)) hp.tables hp.io (le_trans hp.cost (by omega))

section run
variable {adv : List Val → M (List Val)}

theorem run_pay (c : Nat) (s : State) : (pay c).run s = pure ((), s.paid c) := rfl

theorem run_read (r : Nat) (s : State) : (read r).run s = pure (s.regs r, s) := rfl

theorem run_seq (a b : Stmt) (s : State) :
    (exec adv (.seq a b)).run s = (exec adv a).run s >>= fun p => (exec adv b).run p.2 := by
  simp [exec, StateT.run_bind]

theorem run_ite (c : Nat) (a b : Stmt) (s : State) :
    (exec adv (.ite c a b)).run s = (exec adv (if s.regs c ≠ .num 0 then a else b)).run (s.paid 1) := by
  simp only [exec, StateT.run_bind, run_pay, run_read, pure_bind, State.paid_regs]
  by_cases h : s.regs c = .num 0 <;> simp [h]

theorem run_loop (f c : Nat) (body : Stmt) (s : State) :
    (exec adv (.loop f c body)).run s = (loopAux c (exec adv body) (s.regs f).toNat).run (s.paid 1) := by
  simp only [exec, StateT.run_bind, run_pay, run_read, pure_bind, State.paid_regs]

theorem run_loopAux_succ (c : Nat) (m : M Unit) (k : Nat) (s : State) :
    (loopAux c m (k + 1)).run s = if s.regs c ≠ .num 0 then
      m.run (s.paid 1) >>= fun p => (loopAux c m k).run p.2 else pure ((), s.paid 1) := by
  simp only [loopAux, StateT.run_bind, run_pay, run_read, pure_bind, State.paid_regs]
  by_cases h : s.regs c = .num 0 <;> simp [h, StateT.run_bind]

theorem run_sample (d b : Nat) (s : State) :
    (exec adv (.sample d b)).run s = (fun x : Fin ((s.regs b).toNat - 1 + 1) =>
      ((), (s.paid (linear [(s.regs b).size] (Val.num x.val).size)).set d (.num x.val))) <$>
      ($[0..(s.regs b).toNat - 1] : ProbComp _) := by
  simp [exec, Machine.emit, run_pay, Machine.write, run_read, StateT.run_bind,
    map_eq_bind_pure_comp]
  rfl

end run

section prun

theorem prun_pay (c : Nat) (s : PM.State) :
    (PM.pay c).run s = pure ((), { s with cost := s.cost + c }) := rfl

theorem prun_read (r : Nat) (s : PM.State) : (PM.read r).run s = pure (s.regs r, s) := rfl

theorem prun_seq (a b : PM.Stmt) (s : PM.State) :
    (PM.exec (.seq a b)).run s = (PM.exec a).run s >>= fun p => (PM.exec b).run p.2 := by
  simp [PM.exec, StateT.run_bind]

theorem prun_ite (c : Nat) (a b : PM.Stmt) (s : PM.State) :
    (PM.exec (.ite c a b)).run s =
      (PM.exec (if s.regs c ≠ .num 0 then a else b)).run { s with cost := s.cost + 1 } := by
  simp only [PM.exec, StateT.run_bind, prun_pay, prun_read, pure_bind]
  by_cases h : s.regs c = .num 0 <;> simp [h]

theorem prun_loop (f c : Nat) (body : PM.Stmt) (s : PM.State) :
    (PM.exec (.loop f c body)).run s =
      (PM.loopAux c (PM.exec body) (s.regs f).toNat).run { s with cost := s.cost + 1 } := by
  simp only [PM.exec, StateT.run_bind, prun_pay, prun_read, pure_bind]

theorem prun_loopAux_succ (c : Nat) (m : PM.M Unit) (k : Nat) (s : PM.State) :
    (PM.loopAux c m (k + 1)).run s = if s.regs c ≠ .num 0 then
      m.run { s with cost := s.cost + 1 } >>= fun p => (PM.loopAux c m k).run p.2
      else pure ((), { s with cost := s.cost + 1 }) := by
  simp only [PM.loopAux, StateT.run_bind, prun_pay, prun_read, pure_bind]
  by_cases h : s.regs c = .num 0 <;> simp [h, StateT.run_bind]

theorem prun_sample (d b : Nat) (s : PM.State) :
    (PM.exec (.sample d b)).run s = (fun x : Fin ((s.regs b).toNat - 1 + 1) =>
      ((), PM.State.mk (Function.update s.regs d (.num x.val)) s.tables
        (s.cost + PM.linear [(s.regs b).size] (PM.Val.num x.val).size) s.io)) <$>
      ($[0..(s.regs b).toNat - 1] : ProbComp _) := by
  simp [PM.exec, PM.emit, prun_pay, PM.write, prun_read, StateT.run_bind,
    map_eq_bind_pure_comp]

theorem prun_op (d : Nat) (o : PM.Op) (args : List Nat) (s : PM.State) :
    (PM.exec (.op d o args)).run s = pure ((), { s with
      cost := s.cost + o.priceOf (args.map s.regs),
      regs := Function.update s.regs d (o.eval (args.map s.regs)) }) := by
  simp [PM.exec, PM.emit, PM.pay, PM.write, StateT.run_bind, Mach.mapM_read_run]

end prun

end RsaPss.Proofs.Compile
