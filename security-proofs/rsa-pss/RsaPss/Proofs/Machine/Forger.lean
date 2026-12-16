module

public import RsaPss.Proofs.PM
public import RsaPss.Proofs.Inverter
public import RsaPss.Proofs.Reduction
import RsaPss.Proofs.Machine.Cost
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Reduction

open OracleSpec OracleComp

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

def triesV (v : View) : Nat := (v.1 rTries).toNat

def triesS (s : State) : Nat := (s.regs rTries).toNat

theorem exec_supp {st : Stmt} {s : State} {v : View} (hv : view s = toMap v) {p : Unit × State}
    (hp : p ∈ support ((exec st).run s)) :
    ∃ q ∈ support (execC st v), view p.2 = toMap q.1 ∧ p.2.cost = s.cost + q.2 ∧ p.2.io = s.io := by
  have : (view p.2, p.2.cost, p.2.io) ∈ support
      ((fun q => (toMap q.1, s.cost + q.2, s.io)) <$> execC st v) := by
    rw [← exec_cost st s v hv, support_map]; exact ⟨p, hp, rfl⟩
  rw [support_map] at this
  obtain ⟨q, hq, he⟩ := this
  simp only [Prod.mk.injEq] at he
  exact ⟨q, hq, he.1.symm, he.2.1.symm, he.2.2.symm⟩

theorem triesS_eq {s : State} {v : View} (hv : view s = toMap v) : triesS s = triesV v := by
  have : s.regs = v.1 := congrArg Prod.fst hv
  simp only [triesS, triesV, this]

theorem view_upd {s : State} {v : View} (hv : view s = toMap v) (d : Nat) (x : Val) {s' : State}
    (hr : s'.regs = Function.update s.regs d x) (ht : s'.tables = s.tables) :
    view s' = toMap (upd v d x) := by
  have h1 : s.regs = v.1 := congrArg Prod.fst hv
  have h2 : s.tables = (toMap v).2 := congrArg Prod.snd hv
  simp only [view, toMap, upd, hr, ht, h1] at h2 ⊢
  rw [h2]

variable {I : View → Prop} {K W cX : Nat}

def IS (I : View → Prop) (s : State) : Prop := ∃ v, view s = toMap v ∧ I v

def HBound (I : View → Prop) (K cX : Nat) (proc : Stmt) (H : Nat) : Prop :=
  ∀ v X, I v → ∀ q ∈ support (execC proc (upd v 3 (.bytes X))),
    I q.1 ∧ q.2 + (2 * (q.1.1 4).size + 2) + K * triesV q.1 ≤
      K * triesV v + H + cX * X.length

theorem answer_bnd {proc : Stmt} {H : Nat} (h : HBound I K cX proc H) (X : List UInt8)
    {s : State} (hI : IS I s) :
    ∀ z ∈ support ((answer proc X).run s), IS I z.2 ∧
      z.2.cost + K * triesS z.2 ≤ s.cost + K * triesS s + H + cX * X.length ∧
      z.2.io = s.io + X.length := by
  intro z hz
  obtain ⟨v, hv, hIv⟩ := hI
  have hrun : (answer proc X).run s = (fun p : Unit × State => ((p.2.regs 4).toBytes,
      { p.2 with cost := p.2.cost + (2 * (p.2.regs 4).size + 2) })) <$>
      (exec proc).run
        { s with io := s.io + X.length, regs := Function.update s.regs 3 (.bytes X) } := by
    simp [answer, PM.write, PM.read, PM.pay, StateT.run_bind, map_eq_bind_pure_comp]
  rw [hrun, support_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  have hv' := view_upd hv 3 (.bytes X)
    (s' := { s with io := s.io + X.length, regs := Function.update s.regs 3 (.bytes X) }) rfl rfl
  obtain ⟨q, hq, hvq, hc, hio⟩ := exec_supp hv' hp
  obtain ⟨hIq, hb⟩ := h v X hIv q hq
  have h4 : p.2.regs 4 = q.1.1 4 := congrFun (congrArg Prod.fst hvq) 4
  have hvq' : view { p.2 with cost := p.2.cost + (2 * (p.2.regs 4).size + 2) } = toMap q.1 := hvq
  refine ⟨⟨q.1, hvq', hIq⟩, ?_, hio⟩
  rw [triesS_eq hvq', triesS_eq hv]
  dsimp only at hc ⊢
  rw [hc, h4]
  omega

theorem forger_cost {Pg : Prog} {H S : Nat} (hH : HBound I K cX Pg.hash H)
    (hS : HBound I K cX Pg.sign S) {L : Nat} {α : Type} (oa : OracleComp (ForgerOracles L) α) :
    ∀ {qS qH : Nat}, oa.IsQueryBoundP (·.isRight) qS →
      oa.IsQueryBoundP (fun q => q.elim Sum.isRight (fun _ => false)) qH →
      ∀ s, IS I s → ∀ z ∈ support ((simulateQ (handlers L Pg) oa).run s),
        IS I z.2 ∧ s.io ≤ z.2.io ∧
        z.2.cost + K * triesS z.2 + cX * s.io ≤
          s.cost + K * triesS s + H * qH + S * qS + cX * z.2.io := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro qS qH _ _ s hI z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hI, le_rfl, by dsimp only; omega⟩
  | query_bind t k ih =>
    intro qS qH h1 h2 s hI z hz
    rw [isQueryBoundP_query_bind_iff] at h1 h2
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    have hp' : p ∈ support ((handlers L Pg t).run s) := hp
    rcases t with (u | X) | msg
    · simp only [Sum.isRight_inl, Sum.elim_inl, Bool.false_eq_true, ite_false] at h1 h2
      have hs : p.2 = s := by
        have e : (handlers L Pg) (.inl (.inl u)) = QueryImpl.ofLift unifSpec M u := rfl
        rw [e] at hp'
        simp [QueryImpl.ofLift_apply] at hp'
        obtain ⟨_, rfl⟩ := hp'
        rfl
      have := ih p.1 (h1.2 p.1) (h2.2 p.1) p.2 (hs ▸ hI) z hz
      rw [hs] at this
      exact this
    · simp only [Sum.isRight_inl, Sum.elim_inl, Sum.isRight_inr, Bool.false_eq_true,
        ite_false, ite_true, not_true, false_or] at h1 h2
      obtain ⟨q, rfl⟩ : ∃ q, qH = q + 1 := ⟨qH - 1, by omega⟩
      obtain ⟨pv, ps⟩ := p
      have hq : ((pv, ps) : Vector UInt8 L × State) ∈ support ((answer Pg.hash X >>= fun a =>
          pure (Vector.ofFn fun i : Fin L => a.getD i 0) : M _).run s) := hp'
      simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hq
      obtain ⟨p₀, hp₀, -, rfl⟩ := hq
      obtain ⟨hI₀, c₀, io₀⟩ := answer_bnd hH X hI p₀ hp₀
      obtain ⟨hIz, ioz, cz⟩ := ih _ (h1.2 _) (by simpa using h2.2 _) p₀.2 hI₀ z hz
      refine ⟨hIz, by omega, ?_⟩
      rw [io₀] at cz ioz
      nlinarith
    · simp only [Sum.isRight_inr, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true,
        not_true, false_or] at h1 h2
      obtain ⟨q, rfl⟩ : ∃ q, qS = q + 1 := ⟨qS - 1, by omega⟩
      have hq : p ∈ support ((answer Pg.sign msg : M _).run s) := hp'
      obtain ⟨hI₀, c₀, io₀⟩ := answer_bnd hS msg hI p hq
      obtain ⟨hIz, ioz, cz⟩ := ih _ (by simpa using h1.2 _) (h2.2 _) p.2 hI₀ z hz
      refine ⟨hIz, by omega, ?_⟩
      rw [io₀] at cz ioz
      nlinarith

def preS (n e y : Nat) : State :=
  { start n e y with
    cost := (start n e y).cost + (2 * ((Val.num n).size + (Val.num e).size + (Val.num y).size) + 4) }

theorem run_supportS {L : Nat} (p : Prog) (adv : Forger L) (n e y : Nat) {out : Nat × State}
    (h : out ∈ support (PM.run L p adv ⟨n, e⟩ y)) :
    ∃ s₁ : State, ((), s₁) ∈ support ((exec p.setup).run (preS n e y)) ∧
      ∃ msg sig : List UInt8, ∃ s₂ : State,
        ((msg, sig), s₂) ∈ support ((simulateQ (handlers L p)
          (adv ⟨(s₁.regs 0).toNat, (s₁.regs 1).toNat⟩)).run s₁) ∧
        ∃ s₃ : State, ((), s₃) ∈ support ((exec p.finish).run
          { s₂ with
            regs := Function.update (Function.update s₂.regs 3 (.bytes msg)) 4 (.bytes sig)
            io := s₂.io + msg.length + sig.length
            cost := s₂.cost +
              linear [(s₁.regs 0).size, (s₁.regs 1).size] (msg.length + sig.length) }) ∧
        out.2 = { s₃ with cost := s₃.cost + (2 * (s₃.regs 5).size + 2) } := by
  unfold PM.run at h
  simp only [PM.pay, PM.read, PM.write, StateT.run_bind, StateT.run_modify, StateT.run_get,
    StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff, map_pure, support_map, Set.mem_image] at h
  obtain ⟨⟨u₁, s₁⟩, h₁, ⟨⟨msg, sig⟩, s₂⟩, h₂, ⟨u₃, s₃⟩, h₃, rfl⟩ := h
  cases u₁; cases u₃
  exact ⟨s₁, h₁, msg, sig, s₂, h₂, s₃, h₃, rfl⟩

theorem run_cost_of {L n e y tr : Nat} (Pg : Prog) (adv : Forger L) {qS qH Ks H S F : Nat}
    (hQ : (adv ⟨n, e⟩).IsQueryBoundP (·.isRight) qS ∧
      (adv ⟨n, e⟩).IsQueryBoundP (fun q => q.elim Sum.isRight (fun _ => false)) qH)
    (hSet : ∀ q ∈ support (execC Pg.setup (startL n e y)),
      I q.1 ∧ q.2 ≤ Ks ∧ triesV q.1 = tr)
    (hH : HBound I K cX Pg.hash H) (hS : HBound I K cX Pg.sign S)
    (hF : ∀ v msg sig, I v → ∀ q ∈ support (execC Pg.finish (upd (upd v 3 (.bytes msg)) 4 (.bytes sig))),
      q.2 + (2 * (q.1.1 5).size + 2) ≤ K * triesV v + F + cX * (msg.length + sig.length))
    (h01 : ∀ v, I v → (v.1 0).size + (v.1 1).size ≤ 2 * W)
    (hne : (Val.num n).size + (Val.num e).size + (Val.num y).size ≤ 3 * W)
    (hpk : ∀ v, I v → v.1 0 = .num n ∧ v.1 1 = .num e) :
    ∀ out ∈ support (PM.run L Pg adv ⟨n, e⟩ y),
      out.2.cost ≤ Ks + K * tr + H * qH + S * qS + F + (8 * W + 5) +
        (cX + 1) * out.2.io := by
  intro out hout
  obtain ⟨s₁, hp1, msg, sig, s₂, hp2, s₃, hx, hout'⟩ := run_supportS Pg adv n e y hout
  obtain ⟨q₁, hq₁, hv₁, hc₁, hio₁⟩ := exec_supp (s := preS n e y) (view_start n e y) hp1
  obtain ⟨hI₁, hk₁, ht₁⟩ := hSet q₁ hq₁
  have h01' := h01 q₁.1 hI₁
  have hr₁ : s₁.regs = q₁.1.1 := congrArg Prod.fst hv₁
  rw [hr₁, (hpk _ hI₁).1, (hpk _ hI₁).2] at hp2
  simp only [toNat_num] at hp2
  obtain ⟨⟨v₂, hv₂, hI₂⟩, io₂, c₂⟩ := forger_cost hH hS (adv ⟨n, e⟩) hQ.1 hQ.2 s₁ ⟨q₁.1, hv₁, hI₁⟩
    _ hp2
  have hv₃ := view_upd (view_upd hv₂ 3 (.bytes msg) (s' := { s₂ with
    regs := Function.update s₂.regs 3 (.bytes msg) }) rfl rfl) 4 (.bytes sig)
    (s' := { s₂ with
            regs := Function.update (Function.update s₂.regs 3 (.bytes msg)) 4 (.bytes sig)
            io := s₂.io + msg.length + sig.length
            cost := s₂.cost +
              linear [(s₁.regs 0).size, (s₁.regs 1).size] (msg.length + sig.length) }) rfl rfl
  obtain ⟨q₃, hq₃, hvq₃, hc₃, hio₃⟩ := exec_supp hv₃ hx
  have hb₃ := hF v₂ msg sig hI₂ q₃ hq₃
  have h5 : s₃.regs 5 = q₃.1.1 5 := congrFun (congrArg Prod.fst hvq₃) 5
  rw [triesS_eq hv₁, ht₁, hc₁, triesS_eq hv₂, hio₁] at c₂
  rw [hout']
  dsimp only at hc₃ hio₃ hio₁ c₂ io₂ ⊢
  simp only [preS, start] at c₂ io₂ hc₁ hio₁
  rw [hc₃, hio₃, h5]
  simp only [linear, List.sum_cons, List.sum_nil, hr₁] at hc₃ ⊢
  have hm : msg.length + sig.length ≤ s₂.io + msg.length + sig.length := by omega
  have hm' := Nat.mul_le_mul_left (cX + 1) (show s₂.io + (msg.length + sig.length) ≤
    s₂.io + msg.length + sig.length by omega)
  nlinarith

end RsaPss.Proofs.Mach
