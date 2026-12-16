module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Tactic
import RsaPss.Proofs.Machine.Sim
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Machine.Hash
import all RsaPss.Proofs.Machine.Sign
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import all RsaVerify

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

variable {L n e y : Nat}

abbrev Abs := (List UInt8 → Option (List UInt8)) × (List UInt8 → Option (List UInt8)) × Nat

def absRef (L n : Nat) (Tt : Table L × Nat) : Abs :=
  (listMap (Tt.1.map (enc L n)), listMap (Tt.1.filterMap (idx L n)), Tt.2)

open Classical in
noncomputable def absM (L n e y : Nat) (v : MView) : Option Abs :=
  if Consts L n e y v.1 ∧ (∃ t, v.1 rTries = .num t) ∧ ∀ i, 2 ≤ i → v.2 i = fun _ => none then
    some (v.2 0, v.2 1, (v.1 rTries).toNat)
  else none

noncomputable def absS (L n e y : Nat) (s : State) : Option Abs := absM L n e y (view s)

def OnlyTwo (v : View) : Prop := ∀ i, 2 ≤ i → v.2 i = []

theorem absM_of_good {v : View} {T : Table L} {t : Nat} (hG : Good L n e y v T t)
    (h2 : OnlyTwo v) : absM L n e y (toMap v) = some (absRef L n (T, t)) := by
  have hc : Consts L n e y (toMap v).1 ∧ (∃ t, (toMap v).1 rTries = .num t) ∧
      ∀ i, 2 ≤ i → (toMap v).2 i = fun _ => none :=
    ⟨hG.consts, ⟨t, hG.tries⟩, fun i hi => by simp [toMap, h2 i hi]⟩
  rw [absM, if_pos hc]
  simp [toMap, absRef, hG.tab0, hG.tab1, hG.tries, Val.toNat]

theorem good_of_absM {s : State} {T : Table L} {t : Nat}
    (h : absS L n e y s = some (absRef L n (T, t))) (hT : Small n T) :
    ∃ v, view s = toMap v ∧ Good L n e y v T t ∧ OnlyTwo v := by
  unfold absS absM at h
  split at h
  · rename_i hc
    obtain ⟨hC, ⟨t', ht'⟩, h2⟩ := hc
    simp only [absRef, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h0, h1, htt⟩ := h
    refine ⟨(s.regs, fun i => if i = 0 then T.map (enc L n) else if i = 1 then
      T.filterMap (idx L n) else []), ?_, ⟨hC, ?_, by simp, by simp, hT⟩, fun i hi => ?_⟩
    · refine Prod.ext rfl (funext fun i => ?_)
      by_cases hi0 : i = 0
      · subst hi0; simpa [toMap, view] using h0
      by_cases hi1 : i = 1
      · subst hi1; simpa [toMap, view] using h1
      simpa [toMap, view, hi0, hi1] using h2 i (by omega)
    · simp only [view] at ht' htt
      rw [ht'] at htt
      simp only [Val.toNat] at htt
      simpa [htt] using ht'
    · simp only; rw [if_neg (by omega), if_neg (by omega)]
  · cases h

theorem absM_erase {S : Nat → Bool} (hC : ∀ r ∈ constRegs, S r = false) (hT : S rTries = false)
    (v : View) : absM L n e y (toMap (erase S v)) = absM L n e y (toMap v) := by
  have hr : ∀ r, S r = false → (toMap (erase S v)).1 r = (toMap v).1 r := fun r h => by
    simp [toMap, erase, h]
  have hcon : Consts L n e y (toMap (erase S v)).1 ↔ Consts L n e y (toMap v).1 :=
    ⟨fun h => h.of_eq fun r hr' => (hr r (hC r hr')).symm, fun h => h.of_eq fun r hr' => hr r (hC r hr')⟩
  have htab : (toMap (erase S v)).2 = (toMap v).2 := rfl
  unfold absM
  rw [hr rTries hT, htab]
  rw [propext hcon]

abbrev refImpl (L n e y : Nat) := roImpl L n e y + signImpl L n e y

theorem handlers_unif (p : Prog) (q : unifSpec.Domain) :
    (handlers L p) (.inl (.inl q)) = QueryImpl.ofLift unifSpec M q := rfl

theorem refImpl_unif (q : unifSpec.Domain) :
    (refImpl L n e y) (.inl (.inl q)) = QueryImpl.ofLift unifSpec (StateT (Table L × Nat) ProbComp) q :=
  rfl

theorem unif_step (p : Prog) (q : unifSpec.Domain) (s : State) {Tt : Table L × Nat}
    (h : absS L n e y s = some (absRef L n Tt)) :
    Prod.map id (absS L n e y) <$> ((handlers L p) (.inl (.inl q))).run s =ᵈ
      Prod.map id (some ∘ absRef L n) <$> ((refImpl L n e y) (.inl (.inl q))).run Tt := by
  rw [handlers_unif, refImpl_unif]
  simp [QueryImpl.ofLift_apply, OracleComp.liftM_run_StateT, h]

theorem answer_run (proc : Stmt) (X : List UInt8) (s : State) :
    (answer proc X).run s = (fun p : Unit × State => ((p.2.regs 4).toBytes,
      { p.2 with cost := p.2.cost + (2 * (p.2.regs 4).size + 2) })) <$>
      (exec proc).run
        { s with
          io := s.io + X.length
          regs := Function.update s.regs 3 (.bytes X) } := by
  simp [answer, PM.write, PM.read, PM.pay, StateT.run_bind, map_eq_bind_pure_comp]

theorem handlers_hash (p : Prog) (X : List UInt8) :
    (handlers L p) (.inl (.inr X)) =
      answer p.hash X >>= fun a => pure (Vector.ofFn fun i : Fin L => a.getD i 0) := rfl

theorem refImpl_hash (X : List UInt8) : (refImpl L n e y) (.inl (.inr X)) = hashImpl L n e y X :=
  rfl

theorem handlers_sign (p : Prog) (M : List UInt8) : (handlers L p) (.inr M) = answer p.sign M :=
  rfl

theorem refImpl_sign (M : List UInt8) : (refImpl L n e y) (.inr M) = signImpl L n e y M := rfl

theorem hash_step (hn : 0 < n) (qS qH : Nat) (X : List UInt8) (s : State) {Tt : Table L × Nat}
    (hT : Small n Tt.1) (h : absS L n e y s = some (absRef L n Tt)) :
    Prod.map id (absS L n e y) <$> ((handlers L (prog L qS qH)) (.inl (.inr X))).run s =ᵈ
      Prod.map id (some ∘ absRef L n) <$> ((refImpl L n e y) (.inl (.inr X))).run Tt := by
  obtain ⟨T, t⟩ := Tt
  obtain ⟨v, hv, hG, h2⟩ := good_of_absM h hT
  let F : MView → Vector UInt8 L × Option Abs := fun w =>
    (Vector.ofFn fun i : Fin L => (w.1 rOut).toBytes.getD i 0, absM L n e y w)
  let v₂ : View := upd v 3 (.bytes X)
  have hG₂ : Good L n e y v₂ T t := hG.update_reg (d := 3) (by decide) (by decide) _
  have hrun : Prod.map id (absS L n e y) <$> ((handlers L (prog L qS qH)) (.inl (.inr X))).run s =
      (F ∘ toMap) <$> execR Inverter.hash v₂ := by
    let s₂ : State := { s with
      io := s.io + X.length
      regs := Function.update s.regs 3 (.bytes X) }
    have hv₂ : view s₂ = toMap v₂ := by
      have h₁ : s.regs = v.1 := congrArg Prod.fst hv
      have h₂ : s.tables = fun i => listMap (v.2 i) := congrArg Prod.snd hv
      simp only [s₂, view, toMap, v₂, upd, h₁, h₂]
    rw [show (F ∘ toMap) <$> execR Inverter.hash v₂ = F <$> (toMap <$> execR Inverter.hash v₂)
      by rw [Functor.map_map]; rfl, ← execM_toMap, ← hv₂, ← exec_view, handlers_hash]
    simp [answer_run, F, absS, prog, s₂, Functor.map_map, view]
  have hF : ∀ w, (F ∘ toMap) (erase scratchH w) = (F ∘ toMap) w := fun w => by
    simp only [Function.comp, F, absM_erase (S := scratchH) (by decide) (by decide)]
    simp [toMap, erase, scratchH]
  rw [hrun, refImpl_hash]
  have h1 : (F ∘ toMap) <$> execR Inverter.hash v₂ =
      (F ∘ toMap) <$> (erase scratchH <$> execR Inverter.hash v₂) := by
    simp only [Functor.map_map]; congr 1; funext w; exact (hF w).symm
  rw [h1]
  refine ((hash_spec hn hG₂ (X := X) (by simp [v₂, upd])).map (F ∘ toMap)).trans ?_
  rw [Functor.map_map]
  refine map_of_support fun p hp => ?_
  have hGp := hash_good hn hG₂ hp
  have h2p : OnlyTwo (hashPost n v₂ p) := fun i hi => by
    simp [hashPost, erase, Function.update_of_ne (show i ≠ 0 by omega),
      Function.update_of_ne (show i ≠ 1 by omega), v₂, upd, h2 i hi]
  simp only [Function.comp, F, absM_of_good hGp h2p, Prod.map]
  simp [toMap, hashPost, erase, scratchH, ofFn_getD_toList]

theorem sign_step (hn : 0 < n) (qS qH : Nat) (M : List UInt8) (s : State) {Tt : Table L × Nat}
    (hT : Small n Tt.1) (h : absS L n e y s = some (absRef L n Tt)) :
    Prod.map id (absS L n e y) <$> ((handlers L (prog L qS qH)) (.inr M)).run s =ᵈ
      Prod.map id (some ∘ absRef L n) <$> ((refImpl L n e y) (.inr M)).run Tt := by
  obtain ⟨T, t⟩ := Tt
  obtain ⟨v, hv, hG, h2⟩ := good_of_absM h hT
  let F : MView → List UInt8 × Option Abs := fun w => ((w.1 rOut).toBytes, absM L n e y w)
  let v₂ : View := upd v 3 (.bytes M)
  have hG₂ : Good L n e y v₂ T t := hG.update_reg (d := 3) (by decide) (by decide) _
  have hrun : Prod.map id (absS L n e y) <$> ((handlers L (prog L qS qH)) (.inr M)).run s =
      (F ∘ toMap) <$> execR Inverter.sign v₂ := by
    let s₂ : State := { s with
      io := s.io + M.length
      regs := Function.update s.regs 3 (.bytes M) }
    have hv₂ : view s₂ = toMap v₂ := by
      have h₁ : s.regs = v.1 := congrArg Prod.fst hv
      have h₂ : s.tables = fun i => listMap (v.2 i) := congrArg Prod.snd hv
      simp only [s₂, view, toMap, v₂, upd, h₁, h₂]
    rw [show (F ∘ toMap) <$> execR Inverter.sign v₂ = F <$> (toMap <$> execR Inverter.sign v₂)
      by rw [Functor.map_map]; rfl, ← execM_toMap, ← hv₂, ← exec_view, handlers_sign]
    simp [answer_run, F, absS, prog, s₂, Functor.map_map, view]
  have hF : ∀ w, (F ∘ toMap) (erase scratchS w) = (F ∘ toMap) w := fun w => by
    simp only [Function.comp, F, absM_erase (S := scratchS) (by decide) (by decide)]
    simp [toMap, erase, scratchS, scratchH]
  rw [hrun, refImpl_sign]
  have h1 : (F ∘ toMap) <$> execR Inverter.sign v₂ =
      (F ∘ toMap) <$> (erase scratchS <$> execR Inverter.sign v₂) := by
    simp only [Functor.map_map]; congr 1; funext w; exact (hF w).symm
  rw [h1]
  refine ((sign_spec hn hG₂ (M := M) (by simp [v₂, upd])).map (F ∘ toMap)).trans ?_
  rw [Functor.map_map]
  refine map_of_support fun p hp => ?_
  have hGp := sign_good hn hG₂ hp
  have h2p : OnlyTwo (signPost n v₂ p) := fun i hi => by
    simp [signPost, erase, Function.update_of_ne (show i ≠ 0 by omega),
      Function.update_of_ne (show i ≠ 1 by omega), v₂, upd, h2 i hi]
  simp only [Function.comp, F, absM_of_good hGp h2p, Prod.map]
  simp [toMap, signPost, erase, scratchS, scratchH]

theorem refImpl_small (hn : 0 < n) (q : (ForgerOracles L).Domain) (Tt : Table L × Nat)
    (hT : Small n Tt.1) : ∀ p ∈ support ((refImpl L n e y q).run Tt), Small n p.2.1 := by
  intro p hp
  match q with
  | .inl (.inl q) =>
    rw [refImpl_unif] at hp
    simp [QueryImpl.ofLift_apply] at hp
    obtain ⟨_, rfl⟩ := hp
    exact hT
  | .inl (.inr X) => exact hashImpl_small hn hT hp
  | .inr M => exact signImpl_small hn hT hp

theorem forger_step (hn : 0 < n) (qS qH : Nat) {α : Type} (oa : OracleComp (ForgerOracles L) α)
    (s : State) {Tt : Table L × Nat} (hT : Small n Tt.1) (h : absS L n e y s = some (absRef L n Tt)) :
    Prod.map id (absS L n e y) <$> (simulateQ (handlers L (prog L qS qH)) oa).run s =ᵈ
      Prod.map id (some ∘ absRef L n) <$> (simulateQ (refImpl L n e y) oa).run Tt :=
  simulateQ_proj _ _ _ _ (fun Tt => Small n Tt.1) (refImpl_small hn)
    (fun q s t hT h => match q with
      | .inl (.inl q) => unif_step _ q s h
      | .inl (.inr X) => hash_step hn qS qH X s hT h
      | .inr M => sign_step hn qS qH M s hT h) oa s Tt hT h

end RsaPss.Proofs.Mach
