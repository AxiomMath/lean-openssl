module

public import RsaPss.Proofs.Compile.Table

@[expose] public section

open OracleSpec OracleComp

namespace RsaPss.Proofs.Compile

open Machine Machine.Lib

theorem Sim.refl' {s : State} {sp : PM.State} (h : SimRel sp s) : Sim s sp s sp :=
  ⟨h, le_rfl, rfl, rfl⟩

theorem Sim.paid {s : State} {sp : PM.State} (h : SimRel sp s) (c : Nat) :
    Sim s sp (s.paid c) { sp with cost := sp.cost + c } :=
  ⟨⟨fun r hr => h.regs r hr, h.vals, h.marks⟩, by simp only [State.paid_cost]; omega, rfl, rfl⟩

theorem cond_iff {s : State} {sp : PM.State} (h : SimRel sp s) {c : Nat} (hc : c < R) :
    s.regs (c + 1) ≠ .num 0 ↔ sp.regs c ≠ .num 0 := by
  rw [h.regs c hc, Ne, toV_eq_zero]

theorem prun_skip (sp : PM.State) :
    (PM.exec .skip).run sp = pure ((), { sp with cost := sp.cost + 1 }) := rfl

theorem prun_const (d : Nat) (v : PM.Val) (sp : PM.State) :
    (PM.exec (.const d v)).run sp = pure ((), { sp with
      regs := Function.update sp.regs d v, cost := sp.cost + PM.linear [] v.size }) := by
  simp [PM.exec, PM.emit, prun_pay, PM.write, StateT.run_bind]

theorem prun_sampleBytes (d k : Nat) (sp : PM.State) :
    (PM.exec (.sampleBytes d k)).run sp = (fun u : Vector UInt8 (sp.regs k).toNat =>
      ((), PM.State.mk (Function.update sp.regs d (.bytes u.toList)) sp.tables
        (sp.cost + sampleBytesCost (sp.regs k).toNat (sp.regs k).size) sp.io)) <$>
      ($ᵗ Vector UInt8 (sp.regs k).toNat : ProbComp _) := by
  simp [PM.exec, PM.emit, prun_pay, PM.write, prun_read, StateT.run_bind,
    map_eq_bind_pure_comp]

section
variable (adv : List Val → M (List Val))

theorem coupled_op {d : Nat} {o : PM.Op} {args : List Nat} (hw : wf (.op d o args) = true)
    {sp : PM.State} {s : State} (h : SimRel sp s) :
    Coupled ((exec adv (compile (.op d o args))).run s) ((PM.exec (.op d o args)).run sp)
      (fun a b => Sim s sp a.2 b.2) := by
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨hd, ha⟩, har⟩ := hw
  refine coupled_det adv (prun_op' d o args sp) ?_
  simp only [compile]
  cases ho : prim o with
  | some o' => exact wp_prim ho hd ha h
  | none =>
    cases o <;> simp [prim] at ho <;> simp only [arityOk, beq_iff_eq] at har
    · match args, har with
      | [a, b, m], _ => exact wp_powMod hd (ha a (by simp)) (ha b (by simp)) (ha m (by simp)) h
    · match args, har with
      | [c, a, b, m], _ =>
        exact wp_mulPowMod hd (ha c (by simp)) (ha a (by simp)) (ha b (by simp)) (ha m (by simp)) h
    · match args, har with
      | [a, b], _ => exact wp_gcd hd (ha a (by simp)) (ha b (by simp)) h
    · match args, har with
      | [a, m], _ => exact wp_modInv hd (ha a (by simp)) (ha m (by simp)) h
    · match args, har with
      | [a], _ => exact wp_bits hd (ha a (by simp)) h
    · match args, har with
      | [k, a], _ => exact wp_clearTop hd (ha k (by simp)) (ha a (by simp)) h

theorem exec_coupled : ∀ (st : PM.Stmt), wf st = true → ∀ (sp : PM.State) (s : State),
    SimRel sp s →
    Coupled ((exec adv (compile st)).run s) ((PM.exec st).run sp) (fun a b => Sim s sp a.2 b.2)
  | .skip, _, sp, s, h => coupled_det adv (prun_skip sp) (wp_skip (Sim.paid h 1))
  | .seq a b, hw, sp, s, h => by
    simp only [wf, Bool.and_eq_true] at hw
    simp only [compile]
    rw [run_seq, prun_seq]
    exact (exec_coupled a hw.1 sp s h).bind fun p q hpq =>
      (exec_coupled b hw.2 q.2 p.2 hpq.1).mono fun _ _ h' => hpq.trans h'
  | .const d v, hw, sp, s, h => by
    simp only [wf, decide_eq_true_eq] at hw
    refine coupled_det adv (prun_const d v sp) (wp_const ?_)
    refine sim_write hw h (fun r _ hrd => ?_) (by simp) rfl rfl ?_
    · simp [Function.update_of_ne (show r + 1 ≠ d + 1 by omega)]
    · simp [linear, PM.linear]
  | .op d o args, hw, sp, s, h => coupled_op adv hw h
  | .sample d b, hw, sp, s, h => by
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [compile]
    rw [run_sample, prun_sample, h.regs b hw.2, toNat_toV, size_toV]
    refine Coupled.map_map fun x => ?_
    refine sim_write hw.1 h (fun r _ hrd => ?_) (by simp) rfl rfl ?_
    · simp [Function.update_of_ne (show r + 1 ≠ d + 1 by omega)]
    · have e := size_toV (PM.Val.num x.val)
      simp only [toV_num] at e
      simp [linear, PM.linear, e]
  | .sampleBytes d k, hw, sp, s, h => by
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [compile]
    obtain ⟨f, hf, hd⟩ := sampleBytes_spec s (lt_tmp hw.1) (lt_tmp hw.2) adv
    rw [prun_sampleBytes]
    have e := h.regs k hw.2
    revert f hf hd
    rw [e, toNat_toV, size_toV]
    intro f hf hd
    refine Coupled.of_left hd (Coupled.map_map fun u => ?_)
    exact sim_post le_rfl hw.1 h (hf u) le_rfl
  | .ite c a b, hw, sp, s, h => by
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [compile]
    rw [run_ite, prun_ite]
    have hp := Sim.paid h 1
    by_cases hc : sp.regs c = .num 0
    · have hc' : ¬ s.regs (c + 1) ≠ .num 0 := by rw [cond_iff h hw.1.1]; simpa using hc
      simp only [hc', hc, ne_eq, not_true_eq_false, if_false]
      exact (exec_coupled b hw.2 _ _ hp.1).mono fun _ _ h' => hp.trans h'
    · have hc' : s.regs (c + 1) ≠ .num 0 := by rw [cond_iff h hw.1.1]; exact hc
      simp only [hc', hc, ne_eq, not_false_eq_true, if_true]
      exact (exec_coupled a hw.1.2 _ _ hp.1).mono fun _ _ h' => hp.trans h'
  | .loop f c body, hw, sp, s, h => by
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hf, hc⟩, hb⟩ := hw
    simp only [compile]
    rw [run_loop, prun_loop, h.regs f hf, toNat_toV]
    have hp := Sim.paid h 1
    suffices key : ∀ k s' sp', SimRel sp' s' →
        Coupled ((loopAux (c + 1) (exec adv (compile body)) k).run s')
          ((PM.loopAux c (PM.exec body) k).run sp') (fun a b => Sim s' sp' a.2 b.2) from
      (key _ _ _ hp.1).mono fun _ _ h' => hp.trans h'
    intro k
    induction k with
    | zero =>
      intro s' sp' h'
      exact Coupled.pure' (R := fun (a : Unit × State) (b : Unit × PM.State) => Sim s' sp' a.2 b.2)
        (a := ((), s')) (b := ((), sp')) (Sim.refl' h')
    | succ k ih =>
      intro s' sp' h'
      rw [run_loopAux_succ, prun_loopAux_succ]
      have hq := Sim.paid h' 1
      by_cases hz : sp'.regs c = .num 0
      · have hz' : ¬ s'.regs (c + 1) ≠ .num 0 := by rw [cond_iff h' hc]; simpa using hz
        simp only [hz', hz, ne_eq, not_true_eq_false, if_false]
        exact Coupled.pure' (R := fun (a : Unit × State) (b : Unit × PM.State) => Sim s' sp' a.2 b.2) hq
      · have hz' : s'.regs (c + 1) ≠ .num 0 := by rw [cond_iff h' hc]; exact hz
        simp only [hz', hz, ne_eq, not_false_eq_true, if_true]
        exact (exec_coupled body hb _ _ hq.1).bind fun p q hpq =>
          (ih _ _ hpq.1).mono fun _ _ h'' => hq.trans (hpq.trans h'')
  | .lookup d t k, hw, sp, s, h => by
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact coupled_det adv (prun_lookup d t k sp) (wp_lookupC hw.1 hw.2 h)
  | .insert t k x, hw, sp, s, h => by
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact coupled_det adv (prun_insert t k x sp) (wp_insertC hw.1 hw.2 h)

end

end RsaPss.Proofs.Compile
