module

public import RsaPss.Proofs.Compile.Op

@[expose] public section

open OracleSpec OracleComp

namespace RsaPss.Proofs.Compile

open Machine Machine.Lib

theorem wp_lookup {d t k : Nat} {s : State} {Q : State → Prop}
    (h : Q ((s.paid (linear [(s.regs k).size] ((s.tables t (s.regs k)).getD (.num 0)).size)).set d
      ((s.tables t (s.regs k)).getD (.num 0)))) : WP (.lookup d t k) s Q := by
  intro adv
  refine ⟨_, ?_, h⟩
  simp [exec, emit, run_read, run_pay, Machine.write, StateT.run_bind]
  rfl

theorem wp_insert {t k x : Nat} {s : State} {Q : State → Prop}
    (h : Q { s.paid (linear [(s.regs k).size, (s.regs x).size] 0) with
      tables := Function.update s.tables t
        (Function.update (s.tables t) (s.regs k) (some (s.regs x))) }) :
    WP (.insert t k x) s Q := by
  intro adv
  refine ⟨_, ?_, h⟩
  simp [exec, run_read, run_pay, StateT.run_bind]

theorem length_toBytes_le (v : Val) : v.toBytes.length ≤ v.size := by
  cases v <;> simp [Val.toBytes, Val.size]

theorem prun_lookup (d t k : Nat) (sp : PM.State) :
    (PM.exec (.lookup d t k)).run sp = pure ((), { sp with
      regs := Function.update sp.regs d ((sp.tables t (sp.regs k).toBytes).elim (PM.Val.num 0) PM.Val.bytes)
      cost := sp.cost + 3 * PM.linear [(sp.regs k).size]
        ((sp.tables t (sp.regs k).toBytes).elim (PM.Val.num 0) PM.Val.bytes).size }) := by
  simp [PM.exec, PM.emit, prun_read, prun_pay, PM.write, StateT.run_bind]

theorem toV_elim (o : Option (List UInt8)) :
    toV (o.elim (PM.Val.num 0) PM.Val.bytes) = (o.map Val.bytes).getD (.num 0) := by
  cases o <;> rfl

theorem wp_lookupC {d t k : Nat} (hd : d < R) (hk : k < R) {sp : PM.State} {s : State}
    (h : SimRel sp s) :
    WP (compile (.lookup d t k)) s fun s' => Sim s sp s' { sp with
      regs := Function.update sp.regs d ((sp.tables t (sp.regs k).toBytes).elim (PM.Val.num 0) PM.Val.bytes)
      cost := sp.cost + 3 * PM.linear [(sp.regs k).size]
        ((sp.tables t (sp.regs k).toBytes).elim (PM.Val.num 0) PM.Val.bytes).size } := by
  simp only [compile, tmp]
  mstep; mstep
  refine wp_seqs_one (wp_lookup ?_)
  msimp
  rw [h.regs k hk]
  simp only [toBytes_toV, List.append_nil, toBytes_bytes, h.vals]
  refine sim_write hd h (fun r hr hrd => ?_) ?_ rfl rfl ?_
  · msimp
  · msimp; rw [toV_elim]
  · msimp
    have := length_toBytes_le (toV (sp.regs k))
    simp only [toBytes_toV, size_toV] at this
    simp only [linear, PM.linear, List.sum_cons, List.sum_nil, size_bytes, size_toV,
      List.length_append, List.length_nil, ← toV_elim]
    omega

abbrev insTab (T : Nat → List UInt8 → Option (List UInt8)) (t : Nat) (kb vb : List UInt8) :
    Nat → List UInt8 → Option (List UInt8) :=
  Function.update T t fun k' => (T t k').or (if k' = kb then some vb else none)

theorem prun_insert (t k x : Nat) (sp : PM.State) :
    (PM.exec (.insert t k x)).run sp = pure ((), { sp with
      cost := sp.cost + (5 * PM.linear [(sp.regs k).size, (sp.regs x).size] 0 + 10)
      tables := insTab sp.tables t (sp.regs k).toBytes (sp.regs x).toBytes }) := by
  simp [PM.exec, prun_read, prun_pay, StateT.run_bind]

theorem insTab_of_some {T : Nat → List UInt8 → Option (List UInt8)} {t : Nat} {kb vb : List UInt8}
    {w : List UInt8} (h : T t kb = some w) : insTab T t kb vb = T := by
  funext t' k'
  by_cases ht : t' = t
  · subst ht
    simp only [insTab, Function.update_self]
    by_cases hk : k' = kb
    · subst hk; simp [h]
    · simp [hk]
  · simp [insTab, Function.update_of_ne ht]

theorem wp_insertC {t k x : Nat} (hk : k < R) (hx : x < R) {sp : PM.State} {s : State}
    (h : SimRel sp s) :
    WP (compile (.insert t k x)) s fun s' => Sim s sp s' { sp with
      cost := sp.cost + (5 * PM.linear [(sp.regs k).size, (sp.regs x).size] 0 + 10)
      tables := insTab sp.tables t (sp.regs k).toBytes (sp.regs x).toBytes } := by
  simp only [compile, tmp]
  have hsk := length_toBytes_le (toV (sp.regs k))
  have hsx := length_toBytes_le (toV (sp.regs x))
  simp only [toBytes_toV, size_toV] at hsk hsx
  cstep; cstep; cstep
  refine wp_seqs_cons (List.cons_ne_nil _ _) (wp_lookup ?_)
  (try msimp)
  rw [h.regs k hk, h.regs x hx]
  simp only [toBytes_toV, List.append_nil, toBytes_bytes, h.marks]
  cases hkb : sp.tables t (sp.regs k).toBytes with
  | none =>
    cstep; cstep
    refine wp_seqs_one (wp_ite (fun hc => ?_) (fun hc => ?_))
    · refine wp_seqs_cons (List.cons_ne_nil _ _) (wp_insert ?_)
      cstep
      refine wp_seqs_one (wp_insert ?_)
      (try msimp)
      refine ⟨⟨fun r hr => ?_, fun t' k' => ?_, fun t' k' => ?_⟩, ?_, by msimp, rfl⟩
      · msimp; exact h.regs r hr
      · simp only [insTab, Function.update_apply, State.set_tables, State.paid_tables]
        by_cases ht : t' = t
        · subst ht
          by_cases hk' : k' = (sp.regs k).toBytes
          · subst hk'; simp [hkb]
          · simp [hk', h.vals]
        · have h1 : 2 * t' ≠ 2 * t := by omega
          have h2 : 2 * t' ≠ 2 * t + 1 := by omega
          simp [ht, h1, h2, h.vals]
      · simp only [insTab, Function.update_apply, State.set_tables, State.paid_tables]
        by_cases ht : t' = t
        · subst ht
          by_cases hk' : k' = (sp.regs k).toBytes
          · subst hk'; simp [hkb]
          · simp [hk', h.marks]
        · have h1 : 2 * t' + 1 ≠ 2 * t := by omega
          have h2 : 2 * t' + 1 ≠ 2 * t + 1 := by omega
          simp [ht, h1, h2, h.marks]
      · simp only [State.set_cost, State.paid_cost, linear, PM.linear, List.sum_cons,
          List.sum_nil, size_bytes, size_toV, List.length_nil, Option.map_none, Option.getD_none,
          size_num_zero, size_num_one]
        simp
        omega
    · msimp_at; simp at hc
  | some w =>
    cstep; cstep
    refine wp_seqs_one (wp_ite (fun hc => ?_) (fun hc => ?_))
    · msimp_at; simp at hc
    · rw [insTab_of_some hkb]
      refine wp_skip ?_
      refine ⟨⟨fun r hr => ?_, fun t' k' => ?_, fun t' k' => ?_⟩, ?_, by msimp, rfl⟩
      · msimp; exact h.regs r hr
      · msimp; exact h.vals t' k'
      · msimp; exact h.marks t' k'
      · simp only [State.set_cost, State.paid_cost, linear, PM.linear, List.sum_cons,
          List.sum_nil, size_bytes, size_toV, List.length_nil, Option.map_some, Option.getD_some,
          size_num_zero, size_num_one]
        simp
        omega

end RsaPss.Proofs.Compile
