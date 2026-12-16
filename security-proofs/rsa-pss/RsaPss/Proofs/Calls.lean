module

public import RsaPss.Proofs.Compile.Table

@[expose] public section

open OracleSpec OracleComp

namespace Machine

open RsaPss.Proofs.Compile (run_seq run_ite run_loop run_loopAux_succ run_sample run_pay run_read
  wp_lookup wp_insert)


def Stmt.callFree : Stmt → Bool
  | .seq a b | .ite _ a b => a.callFree && b.callFree
  | .loop _ _ body => body.callFree
  | .call _ _ => false
  | _ => true

def Stmt.callCount : Stmt → Nat
  | .seq a b => a.callCount + b.callCount
  | .ite _ a b => max a.callCount b.callCount
  | .call _ _ => 1
  | _ => 0

def Stmt.loopsFree : Stmt → Bool
  | .seq a b | .ite _ a b => a.loopsFree && b.loopsFree
  | .loop _ _ body => body.callFree
  | _ => true

theorem Stmt.callFree_count : ∀ {st : Stmt}, st.callFree = true →
    st.callCount = 0 ∧ st.loopsFree = true
  | .seq a b, h | .ite _ a b, h => by
    simp only [callFree, Bool.and_eq_true] at h
    have := callFree_count h.1
    have := callFree_count h.2
    simp_all [callCount, loopsFree]
  | .loop _ _ _, h => by simp_all [callCount, loopsFree, callFree]
  | .call _ _, h => by simp [callFree] at h
  | .skip, _ | .const _ _, _ | .op _ _ _, _ | .sample _ _, _ | .lookup _ _ _, _
  | .insert _ _ _, _ => by simp [callCount, loopsFree]

theorem seqs_callFree : ∀ (a : Stmt) (l : List Stmt),
    (Lib.seqs (a :: l)).callFree = (a :: l).all Stmt.callFree
  | a, [] => by rw [Lib.seqs_one]; simp
  | a, b :: l => by
    rw [Lib.seqs_cons_cons, Stmt.callFree, seqs_callFree b l]
    simp

theorem seqs_callCount : ∀ (a : Stmt) (l : List Stmt),
    (Lib.seqs (a :: l)).callCount = ((a :: l).map Stmt.callCount).sum
  | a, [] => by rw [Lib.seqs_one]; simp
  | a, b :: l => by
    rw [Lib.seqs_cons_cons, Stmt.callCount, seqs_callCount b l]
    simp

theorem seqs_loopsFree : ∀ (a : Stmt) (l : List Stmt),
    (Lib.seqs (a :: l)).loopsFree = (a :: l).all Stmt.loopsFree
  | a, [] => by rw [Lib.seqs_one]; simp
  | a, b :: l => by
    rw [Lib.seqs_cons_cons, Stmt.loopsFree, seqs_loopsFree b l]
    simp

def CallsLe {α : Type} (n : Nat) (m : M α) : Prop :=
  ∀ s, ∀ p ∈ support (m.run s), p.2.calls ≤ s.calls + n

theorem CallsLe.bind {α β : Type} {m : M α} {k : α → M β} {a b : Nat} (hm : CallsLe a m)
    (hk : ∀ x, CallsLe b (k x)) : CallsLe (a + b) (m >>= k) := by
  intro s p hp
  simp only [StateT.run_bind, mem_support_bind_iff] at hp
  obtain ⟨q, hq, hp⟩ := hp
  have := hm s q hq
  have := hk q.1 q.2 p hp
  omega

theorem CallsLe.mono {α : Type} {m : M α} {a b : Nat} (h : CallsLe a m) (hab : a ≤ b) :
    CallsLe b m := fun s p hp => le_trans (h s p hp) (by omega)

theorem CallsLe.pure' {α : Type} (x : α) : CallsLe 0 (pure x : M α) := by
  intro s p hp
  simp at hp
  subst hp
  simp

theorem CallsLe.modify (f : State → State) (hf : ∀ s, (f s).calls ≤ s.calls) :
    CallsLe 0 (modify f : M Unit) := by
  intro s p hp
  simp [StateT.run_modify] at hp
  subst hp
  simpa using hf s

theorem CallsLe.get : CallsLe 0 (get : M State) := by
  intro s p hp
  simp at hp
  subst hp
  simp

theorem CallsLe.lift {α : Type} (m : ProbComp α) : CallsLe 0 (liftM m : M α) := by
  intro s p hp
  simp [OracleComp.liftM_run_StateT] at hp
  obtain ⟨_, _, rfl⟩ := hp
  simp

theorem callsLe_of_run {α : Type} {m : M α} (h : ∀ s, ∃ p, m.run s = pure p ∧ p.2.calls = s.calls) :
    CallsLe 0 m := by
  intro s p hp
  obtain ⟨q, hq, hc⟩ := h s
  rw [hq] at hp
  simp at hp
  subst hp
  omega

theorem callsLe_wp {st : Stmt} {adv : List Val → M (List Val)}
    (h : ∀ s, Lib.WP st s fun s' => s'.calls = s.calls) : CallsLe 0 (exec adv st) :=
  callsLe_of_run fun s => by
    obtain ⟨s', h1, h2⟩ := h s adv
    exact ⟨((), s'), h1, h2⟩

theorem callsLe_forIn {β : Type} (ps : List (Nat × Val)) (f : Nat × Val → β → M (ForInStep β))
    (hf : ∀ x b, CallsLe 0 (f x b)) : ∀ b, CallsLe 0 (forIn ps b f) := by
  induction ps with
  | nil => intro b; exact CallsLe.pure' b
  | cons p ps ih =>
    intro b s q hq
    simp only [List.forIn_cons, StateT.run_bind, mem_support_bind_iff] at hq
    obtain ⟨r, hr, hq⟩ := hq
    have h1 := hf p b s r hr
    split at hq
    · simp at hq; subst hq; simpa using h1
    · have := ih _ r.2 q hq; omega

theorem callsLe_exec {adv : List Val → M (List Val)} (hadv : ∀ ins, CallsLe 0 (adv ins)) :
    ∀ st : Stmt, st.loopsFree = true → CallsLe st.callCount (exec adv st)
  | .skip, _ => callsLe_wp fun s => Lib.wp_skip rfl
  | .const d v, _ => callsLe_wp fun s => Lib.wp_const rfl
  | .op d o args, _ => callsLe_wp fun s => Lib.wp_op rfl
  | .lookup d t k, _ => callsLe_wp fun s => wp_lookup rfl
  | .insert t k x, _ => callsLe_wp fun s => wp_insert rfl
  | .sample d b, _ => by
    intro s p hp
    rw [run_sample, support_map] at hp
    obtain ⟨x, _, rfl⟩ := hp
    simp [Stmt.callCount]
  | .seq a b, h => by
    simp only [Stmt.loopsFree, Bool.and_eq_true] at h
    intro s p hp
    rw [run_seq, mem_support_bind_iff] at hp
    obtain ⟨q, hq, hp⟩ := hp
    have := callsLe_exec hadv a h.1 s q hq
    have := callsLe_exec hadv b h.2 q.2 p hp
    simp only [Stmt.callCount]
    omega
  | .ite c a b, h => by
    simp only [Stmt.loopsFree, Bool.and_eq_true] at h
    intro s p hp
    rw [run_ite] at hp
    simp only [Stmt.callCount]
    split at hp
    · have := callsLe_exec hadv a h.1 _ p hp; simp only [State.paid_calls] at this; omega
    · have := callsLe_exec hadv b h.2 _ p hp; simp only [State.paid_calls] at this; omega
  | .loop f c body, h => by
    simp only [Stmt.loopsFree] at h
    obtain ⟨h0, hl⟩ := Stmt.callFree_count h
    have hb := callsLe_exec hadv body hl
    rw [h0] at hb
    have key : ∀ k, CallsLe 0 (loopAux c (exec adv body) k) := by
      intro k
      induction k with
      | zero => exact CallsLe.pure' ()
      | succ k ih =>
        intro s p hp
        rw [run_loopAux_succ] at hp
        split at hp
        · rw [mem_support_bind_iff] at hp
          obtain ⟨q, hq, hp⟩ := hp
          have := hb _ q hq
          have := ih q.2 p hp
          simp at *; omega
        · simp at hp; subst hp; simp
    intro s p hp
    rw [run_loop] at hp
    have := key _ _ p hp
    simp [Stmt.callCount] at this ⊢
    omega
  | .call args dsts, _ => by
    intro s p hp
    simp only [exec, StateT.run_bind, mem_support_bind_iff, Lib.mapM_read_run, support_pure,
      Set.mem_singleton_iff, exists_eq_left, StateT.run_modify] at hp
    obtain ⟨q, hq, r, hr, t, ht, hp⟩ := hp
    have h1 := hadv _ _ q hq
    have h2 := callsLe_forIn _ _ (fun x b => by
      intro s' p' hp'
      simp [Machine.write, StateT.run_bind] at hp'
      subst hp'
      simp) _ _ t ht
    simp [run_pay] at hr hp
    subst hr hp
    simp [Stmt.callCount] at h1 h2 ⊢
    omega

theorem callsLe_simulateQ {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec M)
    (h : ∀ q, CallsLe 0 (impl q)) : ∀ {α : Type} (oa : OracleComp spec α),
    CallsLe 0 (simulateQ impl oa) := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s p hp
    simp at hp
    subst hp
    simp
  | query_bind q k ih =>
    intro s p hp
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hp
    obtain ⟨r, hr, hp⟩ := hp
    have := h q s r hr
    have := ih r.1 r.2 p hp
    omega

theorem callsLe_runAdversary {hs : List Stmt} (hfree : ∀ st ∈ hs, st.callFree = true)
    (adv : Adversary) (ins : List Val) : CallsLe 0 (runAdversary hs adv ins) := by
  have hans : ∀ q, CallsLe 0 (answer hs q) := by
    intro q s p hp
    have hq : (hs.getD q.1 .skip).callFree = true := by
      rw [List.getD_eq_getElem?_getD]
      cases h : hs[q.1]? with
      | none => rfl
      | some st => exact hfree st (List.mem_of_getElem? h)
    obtain ⟨h0, hl⟩ := Stmt.callFree_count hq
    have he := callsLe_exec (adv := fun _ => pure []) (fun _ => CallsLe.pure' _) _ hl
    rw [h0] at he
    simp only [answer, StateT.run_bind, mem_support_bind_iff, StateT.run_modify, Machine.write,
      support_pure, Set.mem_singleton_iff, exists_eq_left, run_read] at hp
    obtain ⟨r, hr, hp⟩ := hp
    have := he _ r hr
    simp at hp this
    subst hp
    simpa using this
  intro s p hp
  simp only [runAdversary, StateT.run_bind, mem_support_bind_iff, StateT.run_modify,
    support_pure, Set.mem_singleton_iff, exists_eq_left, StateT.run_pure] at hp
  obtain ⟨r, hr, hp⟩ := hp
  have := callsLe_simulateQ _ hans (adv ins) s r hr
  try simp at hp
  try subst hp
  simpa using this

theorem calls_run {p : Prog} (hfree : ∀ st ∈ p.handlers, st.callFree = true)
    (hl : p.main.loopsFree = true) (adv : Adversary) (inputs : List Val) :
    ∀ out ∈ support (run p adv inputs), out.2.calls ≤ p.main.callCount := by
  intro out hout
  simp only [run, runFrom, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
  obtain ⟨q, hq, rfl⟩ := hout
  have := callsLe_exec (callsLe_runAdversary hfree adv) _ hl _ q hq
  simpa [start] using this

end Machine
