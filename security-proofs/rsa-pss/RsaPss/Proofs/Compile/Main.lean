module

public import RsaPss.Proofs.Compile.Run

@[expose] public section

open OracleSpec OracleComp

namespace RsaPss.Proofs.Compile

open Machine Machine.Lib

theorem run_coupled {L : Nat} (p : PM.Prog) (h1 : wf p.setup = true) (h2 : wf p.hash = true)
    (h3 : wf p.sign = true) (h4 : wf p.finish = true) (adv : Forger L) (n e y : Nat) :
    Coupled (Machine.run (compileProg p) (toMachineAdversary adv) [.num n, .num e, .num y])
      (PM.run L p adv ⟨n, e⟩ y)
      (fun a b => a.1.toNat = b.1 ∧ a.2.cost ≤ b.2.cost + 8 * a.2.io ∧ b.2.io ≤ a.2.io) := by
  unfold Machine.run Machine.runFrom PM.run
  simp only [PM.pay, PM.read, PM.write, StateT.run_bind, StateT.run_modify, StateT.run_get,
    StateT.run_pure, pure_bind, bind_assoc]
  simp only [compileProg, mainS, tmp, R]
  set adv' := runAdversary [coinH, wrap (compile p.hash), wrap (compile p.sign)] (toMachineAdversary adv)
  set sp₀ : PM.State := { PM.start n e y with cost := (PM.start n e y).cost +
    (2 * ((PM.Val.num n).size + (PM.Val.num e).size + (PM.Val.num y).size) + 4) } with hsp₀
  obtain ⟨s₄, hrun, hS₄, hc₄, hio₄⟩ : ∃ s₄ : State,
      (exec adv' (seqs [.const (400 + 1) (.num 0), .op 3 .add [2, 400 + 1], .op 2 .add [1, 400 + 1],
        .op 1 .add [0, 400 + 1], compile p.setup, .call [1, 2] [4, 5], compile p.finish,
        .const (400 + 1) (.num 0), .op 0 .add [6, 400 + 1]])).run (start [.num n, .num e, .num y]) =
      (exec adv' (seqs [compile p.setup, .call [1, 2] [4, 5], compile p.finish,
        .const (400 + 1) (.num 0), .op 0 .add [6, 400 + 1]])).run s₄ ∧
      SimRel sp₀ s₄ ∧ s₄.cost = sp₀.cost ∧ s₄.io = 0 := by
    refine ⟨_, by
      rw [run_seqs_cons (List.cons_ne_nil _ _) ((wp_const (Q := fun x => x = _) rfl) _),
        run_seqs_cons (List.cons_ne_nil _ _) ((wp_op (Q := fun x => x = _) rfl) _),
        run_seqs_cons (List.cons_ne_nil _ _) ((wp_op (Q := fun x => x = _) rfl) _),
        run_seqs_cons (List.cons_ne_nil _ _) ((wp_op (Q := fun x => x = _) rfl) _)], ?_, ?_, ?_⟩
    · refine ⟨fun r hr => ?_, fun t k => ?_, fun t k => ?_⟩
      · simp only [R] at hr
        msimp
        simp only [sp₀, PM.start, Machine.start]
        rcases r with _ | _ | _ | r
        · simp
        · simp
        · simp
        · msimp
          simp
      · msimp; simp [sp₀, PM.start, Machine.start]
      · msimp; simp [sp₀, PM.start, Machine.start]
    · msimp
      simp only [sp₀, PM.start, Machine.start, linear, List.sum_cons, List.sum_nil, toNat_num,
        Nat.add_zero, size_num_zero, List.getD_cons_zero, List.getD_cons_succ]
      have := size_toV (PM.Val.num n)
      have := size_toV (PM.Val.num e)
      have := size_toV (PM.Val.num y)
      simp only [toV_num] at *
      omega
    · msimp; rfl
  rw [hrun, seqs_cons_cons, run_seq, bind_assoc]
  refine (exec_coupled adv' p.setup h1 sp₀ s₄ hS₄).bind fun x xp hx => ?_
  rw [seqs_cons_cons, run_seq, bind_assoc]
  simp only [adv', exec, runAdversary, toMachineAdversary, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    run_read, run_pay, List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc, StateT.run_pure,
    StateT.run_modify, StateT.run_map, List.map_cons, List.map_nil]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.forIn_cons, List.forIn_nil,
    Machine.write, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]
  obtain ⟨hS, hc, hio, hio'⟩ := hx
  have h0 : sp₀.io = 0 := rfl
  have hI : HInv x.2 xp.2 := ⟨hS, by omega, by omega⟩
  rw [hS.regs 0 (by simp [R]), hS.regs 1 (by simp [R])]
  simp only [toNat_toV, List.getD_cons_zero, List.getD_cons_succ]
  refine (coupled_simulateQ₂ (forgerImpl L) (answer _) (PM.handlers L p) HInv
    (fun q s t h => query_coupled p h2 h3 q h) (adv _) { x.2 with calls := x.2.calls + 1 } xp.2
    (⟨⟨hI.1.regs, hI.1.vals, hI.1.marks⟩, hI.2.1, hI.2.2⟩ :
      HInv { x.2 with calls := x.2.calls + 1 } xp.2)).bind fun a b hab => ?_
  rcases a with ⟨⟨m, sg⟩, a2⟩
  rcases b with ⟨⟨m', sg'⟩, b2⟩
  obtain ⟨he, hS', hc', hio''⟩ := hab
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  dsimp only
  rw [seqs_cons_cons, run_seq, bind_assoc]
  refine (exec_coupled _ p.finish h4 _ _ ?_).bind fun f fp hf => ?_
  · refine ⟨fun r hr => ?_, fun t k => ?_, fun t k => ?_⟩
    · rcases (show r = 3 ∨ r = 4 ∨ (r ≠ 3 ∧ r ≠ 4) by omega) with rfl | rfl | ⟨h3', h4'⟩
      · simp
      · simp
      · simp only [Function.update_of_ne (show r + 1 ≠ 5 by omega),
          Function.update_of_ne (show r + 1 ≠ 4 by omega), Function.update_of_ne h3',
          Function.update_of_ne h4', State.paid_regs]
        exact hS'.regs r hr
    · exact hS'.vals t k
    · exact hS'.marks t k
  · obtain ⟨hF, hcF, hioF, hioF'⟩ := hf
    have hw : WP (seqs [.const (400 + 1) (.num 0), .op 0 .add [6, 400 + 1]]) f.2 fun f' =>
        (f'.regs 0).toNat = (fp.2.regs 5).toNat ∧
        f'.cost ≤ f.2.cost + (2 * (fp.2.regs 5).size + 2) ∧ f'.io = f.2.io := by
      cstep; cstep
      rw [hF.regs 5 (by simp [R])]
      refine ⟨by first | msimp | simp, ?_, by first | msimp | simp⟩
      try msimp
      have := size_toNat_le (toV (fp.2.regs 5))
      try simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, toNat_num, Nat.add_zero,
        size_toV] at this ⊢
      omega
    obtain ⟨f', hr', hv, hcost, hio'''⟩ := hw adv'
    rw [hr']
    simp only [pure_bind]
    refine Coupled.pure' ⟨hv, ?_, ?_⟩
    all_goals dsimp only at hc' hio'' hcF hioF hioF' hcost hio''' ⊢
    · simp only [State.paid_cost, State.paid_io, size_toV, size_bytes, linear, PM.linear,
        List.sum_cons, List.sum_nil] at hcF hioF hcost hio''' hc' ⊢
      omega
    · simp only [State.paid_io, List.sum_cons, List.sum_nil, size_bytes] at hioF hioF' hio''' hio'' ⊢
      omega

end RsaPss.Proofs.Compile
