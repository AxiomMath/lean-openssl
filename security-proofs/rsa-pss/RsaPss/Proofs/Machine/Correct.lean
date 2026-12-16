module

public import RsaPss.Assumption
public import RsaPss.Proofs.PM
public import RsaPss.Proofs.Inverter
public import RsaPss.Proofs.Reduction
import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Tactic
import RsaPss.Proofs.Machine.Sim
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Machine.Hash
import all RsaPss.Proofs.Machine.Run
import all RsaPss.Proofs.Machine.Verify
import all RsaPss.Proofs.Machine.Result
import all RsaPss.Proofs.Reduction
import all RsaPss.Proofs.Key

open OracleSpec OracleComp

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

variable {L n e y : Nat}

theorem Good.erase' {S : Nat → Bool} (hC : ∀ r ∈ constRegs, S r = false) (hT : S rTries = false)
    {a : View} {T : Table L} {t : Nat} (h : Good L n e y a T t) : Good L n e y (erase S a) T t :=
  ⟨h.consts.of_eq fun r hr => by simp [erase, hC r hr], by simpa [erase, hT] using h.tries,
    h.tab0, h.tab1, h.small⟩

noncomputable def resF (L n e y : Nat) (S : List UInt8) (u : View) : Nat :=
  match absL L n e y u with
  | some Tt => resultVal n e y S Tt.1
  | none => 0

theorem verify_result (hn : 0 < n) {w : View} {T : Table L} {t : Nat} (hG : Good L n e y w T t)
    {M S : List UInt8} (hM : w.1 200 = .bytes M) (hS : w.1 201 = .bytes S) :
    (fun u : View => (u.1 rRes).toNat) <$> (execR Inverter.verify w >>= execR Inverter.result) =ᵈ
      (fun p => resultVal n e y S p.2.1) <$> (pssVerifyWith (hashImpl L n e y) n e M S L).run (T, t) := by
  have hspec := verify_spec hn hG hM hS
  have hsupp : ∀ u ∈ support (execR Inverter.verify w), ∃ p ∈ support
      ((pssVerifyWith (hashImpl L n e y) n e M S L).run (T, t)),
      Good L n e y u p.2.1 p.2.2 ∧ u.1 201 = .bytes S := fun u hu => by
    have : erase scratchV u ∈ support (erase scratchV <$> execR Inverter.verify w) := by
      rw [support_map]; exact ⟨u, hu, rfl⟩
    rw [support_eq_of_evalDistEq hspec, support_map] at this
    obtain ⟨p, hp, hpu⟩ := this
    refine ⟨p, hp, Good.of_erase (S := scratchV) (by decide) (by decide) ?_, ?_⟩
    · rw [← hpu]; exact (verify_good hn hG hp).erase' (by decide) (by decide)
    · have := congrFun (congrArg Prod.fst hpu) 201
      simp [erase, scratchV, scratchH, statePost] at this
      rw [← this, hS]
  rw [map_bind]
  have step1 : (execR Inverter.verify w >>= fun u => (fun u : View => (u.1 rRes).toNat) <$>
      execR Inverter.result u) =ᵈ
      (execR Inverter.verify w >>= fun u => pure (resF L n e y S u)) :=
    evalDistEq_bind_of_support _ fun u hu => by
      obtain ⟨p, -, hGu, hSu⟩ := hsupp u hu
      obtain ⟨h1, h2⟩ := result_spec hn hGu hSu (verify_203 hS hG.consts.hK u hu)
      rw [h1, map_pure, h2]
      simp [resF, absL_of_good hGu]
  refine step1.trans ?_
  simp only [bind_pure_comp]
  have hF : ∀ u, resF L n e y S (erase scratchV u) = resF L n e y S u := fun u => by
    simp only [resF, absL_erase (S := scratchV) (by decide) (by decide)]
  have h1 : resF L n e y S <$> execR Inverter.verify w =
      resF L n e y S <$> (erase scratchV <$> execR Inverter.verify w) := by
    simp [Functor.map_map, hF]
  rw [h1]
  refine (hspec.map (resF L n e y S)).trans ?_
  rw [Functor.map_map]
  refine map_of_support fun p hp => ?_
  show resF L n e y S (erase scratchV (statePost n w p.2)) = _
  rw [hF]
  simp only [resF, absL_of_good (verify_good hn hG hp)]

noncomputable def Gref (L n e y : Nat) (fs : List UInt8 × List UInt8) (Tt : Table L × Nat) :
    ProbComp Nat :=
  (fun p => resultVal n e y fs.2 p.2.1) <$> (pssVerifyWith (hashImpl L n e y) n e fs.1 fs.2 L).run Tt

theorem finish_step (hn : 0 < n) {P : Prog} (hPf : P.finish = Inverter.finish)
    {M S : List UInt8} {s s₃ : State} {T : Table L} {t : Nat} (hT : Small n T)
    (h : absS L n e y s = some (absRef L n (T, t)))
    (h₃ : view s₃ = (Function.update (Function.update s.regs 3 (.bytes M)) 4 (.bytes S), s.tables)) :
    (StateT.run (exec P.finish) s₃ >>= fun a => pure (a.2.regs 5).toNat) =ᵈ
      Gref L n e y (M, S) (T, t) := by
  obtain ⟨v, hv, hG, -⟩ := good_of_absM h hT
  have hr : s.regs = v.1 := congrArg Prod.fst hv
  have htb : s.tables = (toMap v).2 := congrArg Prod.snd hv
  let w₀ : View := (Function.update (Function.update v.1 3 (.bytes M)) 4 (.bytes S), v.2)
  have hv₀ : view s₃ = toMap w₀ := by rw [h₃, hr, htb]; rfl
  have hG₀ : Good L n e y w₀ T t :=
    (hG.update_reg (d := 3) (by decide) (by decide) _).update_reg (d := 4) (by decide)
      (by decide) _
  have key : (fun p => view p.2) <$> (exec Inverter.finish).run s₃ =
      toMap <$> execR Inverter.finish w₀ := by
    rw [exec_view, hv₀, execM_toMap]
  have hrun : (StateT.run (exec P.finish) s₃ >>= fun a => pure (a.2.regs 5).toNat) =
      (fun u : View => (u.1 rRes).toNat) <$> execR Inverter.finish w₀ := by
    have : (StateT.run (exec P.finish) s₃ >>= fun a => pure (a.2.regs 5).toNat) =
        (fun m : MView => (m.1 rRes).toNat) <$>
          ((fun p => view p.2) <$> (exec Inverter.finish).run s₃) := by
      rw [hPf, Functor.map_map, map_eq_bind_pure_comp]; rfl
    rw [this, key, Functor.map_map]; rfl
  rw [hrun]
  let w₂ : View := upd (upd w₀ 200 (.bytes M)) 201 (.bytes S)
  have hfin : execR Inverter.finish w₀ = execR Inverter.verify w₂ >>= execR Inverter.result := by
    have hE : w₀.1 32 = .bytes [] := hG₀.consts.hEmpty
    simp only [Inverter.finish, block, execR, copy, List.map, pure_bind, Op.eval, w₂, hE,
      toBytes_bytes, List.append_nil]
    have hE' : v.1 32 = .bytes [] := hG.consts.hEmpty
    simp [w₀, upd, hE']
  rw [hfin]
  have hG₂ : Good L n e y w₂ T t :=
    (hG₀.update_reg (d := 200) (by decide) (by decide) _).update_reg (d := 201) (by decide)
      (by decide) _
  exact verify_result hn hG₂ (by simp [w₂, upd]) (by simp [w₂, upd])

theorem small_nil : Small (L := L) n [] := fun _ _ _ _ h => by simp at h

theorem gref_congr (hn : 0 < n) (fs : List UInt8 × List UInt8) {T₁ T₂ : Table L} {t₁ t₂ : Nat}
    (h₁ : Small n T₁) (h₂ : Small n T₂) (h : absRef L n (T₁, t₁) = absRef L n (T₂, t₂)) :
    Gref L n e y fs (T₁, t₁) =ᵈ Gref L n e y fs (T₂, t₂) := by
  obtain ⟨v₁, -, hC₁, ht₁, -⟩ := setup_spec L n e y t₁
  let v : View := (v₁.1, fun i => if i = 0 then T₁.map (enc L n) else
    if i = 1 then T₁.filterMap (idx L n) else [])
  have hG : Good L n e y v T₁ t₁ := ⟨hC₁, ht₁, by simp [v], by simp [v], h₁⟩
  have h2 : OnlyTwo v := fun i hi => by simp [v, show i ≠ 0 by omega, show i ≠ 1 by omega]
  let s : State := ⟨v.1, (toMap v).2, 0, 0⟩
  have hs : absS L n e y s = some (absRef L n (T₁, t₁)) := absM_of_good hG h2
  let r₃ : Nat → Val := Function.update (Function.update s.regs 3 (.bytes fs.1)) 4 (.bytes fs.2)
  let s₃ : State := { s with regs := r₃ }
  let P : Prog := ⟨.skip, .skip, .skip, Inverter.finish⟩
  exact (finish_step (P := P) hn rfl h₁ hs (s₃ := s₃) rfl).symm.trans
    (finish_step (P := P) hn rfl h₂ (hs.trans (congrArg some h)) rfl)

open Classical in
noncomputable def Gsel (L n e y : Nat) (q : (List UInt8 × List UInt8) × Option Abs) :
    ProbComp Nat :=
  match q.2 with
  | some A => if h : ∃ Tt : Table L × Nat, Small n Tt.1 ∧ absRef L n Tt = A then
      Gref L n e y q.1 (Classical.choose h) else pure 0
  | none => pure 0

theorem setup_abs {P : Prog} {t : Nat} (hPs : P.setup = setup L t) {s₀ : State}
    (hs₀ : view s₀ = toMap (startL n e y)) :
    ∀ a ∈ support ((exec P.setup).run s₀),
      absS L n e y a.2 = some (absRef L n ([], t)) := by
  intro a ha
  obtain ⟨v₁, hv₁, hC₁, ht₁, htab₁⟩ := setup_spec L n e y t
  have hG₁ : Good L n e y v₁ [] t := ⟨hC₁, ht₁, by simp [htab₁], by simp [htab₁], by simp⟩
  have h2 : OnlyTwo v₁ := fun i _ => by simp [htab₁]
  have : view a.2 ∈ support ((fun p => view p.2) <$> (exec P.setup).run s₀) := by
    rw [support_map]; exact ⟨a, ha, rfl⟩
  rw [exec_view, hPs, hs₀, execM_toMap, hv₁, map_pure] at this
  simp only [support_pure, Set.mem_singleton_iff] at this
  simp only [absS, this, absM_of_good hG₁ h2]

theorem regs01_of_absS {s : State} {A : Abs} (h : absS L n e y s = some A) :
    s.regs 0 = .num n ∧ s.regs 1 = .num e := by
  unfold absS absM at h
  split at h
  · rename_i hc
    exact ⟨hc.1.hn, hc.1.he⟩
  · cases h

theorem run_eq {L n : Nat} (hn : 0 < n) (e y qS qH : Nat) (adv : Forger L) :
    Prod.fst <$> PM.run L (prog L qS qH) adv ⟨n, e⟩ y =ᵈ pssReduction L adv qS qH ⟨n, e⟩ y := by
  simp only [PM.run, StateT.run_bind, map_bind, bind_assoc, StateT.run_modify, PM.write,
    PM.pay, PM.read, StateT.run_get, StateT.run_pure, pure_bind, map_pure]
  have hf := forger_step (e := e) (y := y) hn qS qH (adv ⟨n, e⟩)
  generalize hP : prog L qS qH = P at hf ⊢
  have hsetup := setup_abs (n := n) (e := e) (y := y) (P := P) (t := tries L qS qH)
    (by rw [← hP]; rfl) (s₀ := { start n e y with cost := (start n e y).cost +
      (2 * ((Val.num n).size + (Val.num e).size + (Val.num y).size) + 4) }) rfl
  have hPf : P.finish = Inverter.finish := by rw [← hP]; rfl
  have hsmall : ∀ q ∈ support ((simulateQ (refImpl L n e y) (adv ⟨n, e⟩)).run ([], tries L qS qH)),
      Small n q.2.1 :=
    simulateQ_inv (refImpl L n e y) (fun Tt => Small n Tt.1)
      (fun q t ht p hp => refImpl_small hn q t ht p hp) (adv ⟨n, e⟩) _ small_nil
  let G : (List UInt8 × List UInt8) × Table L × Nat → ProbComp Nat := fun q => Gref L n e y q.1 q.2
  have hmain : ∀ a ∈ support (StateT.run (exec P.setup) { start n e y with
      cost := (start n e y).cost +
        (2 * ((Val.num n).size + (Val.num e).size + (Val.num y).size) + 4) }),
      (StateT.run (simulateQ (handlers L P) (adv ⟨(a.2.regs 0).toNat, (a.2.regs 1).toNat⟩)) a.2 >>= fun b =>
        StateT.run (exec P.finish)
            { regs := Function.update (Function.update b.2.regs 3 (Val.bytes b.1.1)) 4
                (Val.bytes b.1.2),
              tables := b.2.tables,
              cost := b.2.cost + linear [(a.2.regs 0).size, (a.2.regs 1).size]
                (b.1.1.length + b.1.2.length),
              io := b.2.io + b.1.1.length + b.1.2.length } >>= fun c =>
          pure (c.2.regs 5).toNat) =ᵈ
      ((simulateQ (refImpl L n e y) (adv ⟨n, e⟩)).run ([], tries L qS qH) >>= G) := fun a ha => by
    obtain ⟨h0, h1⟩ := regs01_of_absS (hsetup a ha)
    rw [h0, h1]
    simp only [toNat_num]
    refine (bind_proj (Prod.map id (absS L n e y))
      (hf a.2 (Tt := ([], tries L qS qH)) small_nil (hsetup a ha))
      (G := Gsel L n e y) ?_).trans ?_
    · intro b _ hpb
      rw [support_map] at hpb
      obtain ⟨q, hq, hqb⟩ := hpb
      simp only [Prod.map, id, Function.comp, Prod.mk.injEq] at hqb
      obtain ⟨h1, h2⟩ := hqb
      have hex : ∃ Tt : Table L × Nat, Small n Tt.1 ∧ absRef L n Tt = absRef L n q.2 :=
        ⟨q.2, hsmall q hq, rfl⟩
      obtain ⟨hs', hTt⟩ := Classical.choose_spec hex
      have hb : absS L n e y b.2 = some (absRef L n (Classical.choose hex)) := by rw [← h2, hTt]
      simp only [Prod.map, id, Gsel, ← h2, dif_pos hex]
      exact finish_step hn hPf hs' hb (by simp [view])
    · rw [bind_map_left]
      refine evalDistEq_bind_of_support _ fun q hq => ?_
      have hex : ∃ Tt : Table L × Nat, Small n Tt.1 ∧ absRef L n Tt = absRef L n q.2 :=
        ⟨q.2, hsmall q hq, rfl⟩
      obtain ⟨hs', hTt⟩ := Classical.choose_spec hex
      simp only [Gsel, Prod.map, id, Function.comp, dif_pos hex, G]
      exact gref_congr hn q.1 hs' (hsmall q hq) hTt
  refine (evalDistEq_bind_of_support _ hmain).trans ?_
  refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
  unfold pssReduction
  by_cases hy0 : y = 0
  · simp only [hy0, if_true, G, Gref, resultVal]
    exact (EvalDistEq.bind_right _ fun q => OracleComp.EvalDistEq.map_const _ _).trans
      (OracleComp.EvalDistEq.bind_const _ _)
  by_cases hg : Nat.gcd y n ≠ 1
  · simp only [hy0, hg, if_true, if_false, G, Gref, resultVal, not_false_eq_true, ite_true, ↓reduceIte]
    simp only [if_pos hg]
    exact (EvalDistEq.bind_right _ fun q => OracleComp.EvalDistEq.map_const _ _).trans
      (OracleComp.EvalDistEq.bind_const _ _)
  simp only [hy0, hg, if_false, G, Gref, resultVal, not_false_eq_true]
  rw [show tries L qS qH = tryBudget (8 * L) (qH + 2 * qS + 2) from rfl]
  simp only [simRun, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  exact .rfl

theorem rsaAdvantageAt_run (key : RsaKey) (L qS qH : Nat) (adv : Forger L) :
    rsaAdvantageAt key (fun pk y => Prod.fst <$> PM.run L (prog L qS qH) adv pk y) =
      rsaAdvantageAt key (pssReduction L adv qS qH) := by
  unfold rsaAdvantageAt RsaKey.publicKey
  rw [EvalDistEq.evalDist_eq (EvalDistEq.bind_right _ fun x =>
    (run_eq (modulus_pos key) _ _ qS qH adv).bind_left _)]

end RsaPss.Proofs.Mach
