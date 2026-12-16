module

import all RsaPss.Proofs.Euf.Steps

open OracleSpec OracleComp OracleComp.ProgramLogic
open scoped ENNReal
open Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Euf

open Reduction

variable {L : ℕ}

theorem putAll_bad (s : St L) : ∀ es : List (List UInt8 × Vector UInt8 L), (s.putAll es).bad = s.bad
  | [] => rfl
  | e :: es => by
    simp only [St.putAll, List.foldl_cons] at *
    exact (putAll_bad (s.put e.1 e.2) es).trans (put_bad _ _ _)

section Mono

variable (B : ℕ)

theorem hashEager_mono (X : List UInt8) (s : St L) (hs : badF s) :
    ∀ z ∈ support ((hashEager B X).run s), badF z.2 := by
  classical
  intro z hz
  cases hX : s.cache X with
  | some v => rw [hashEager_run_some _ hX] at hz; simp at hz; subst hz; exact hs
  | none =>
    cases hM : isMPrime L X with
    | false =>
      rw [hashEager_run_plain _ hX hM] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨v, -, rfl⟩ := hz
      simpa [badF, put_bad] using hs
    | true =>
      rw [hashEager_run_prog _ hX hM] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨h, -, bs, -, rfl⟩ := hz
      simp only [badF] at hs ⊢
      simp [hs]

theorem progEager_mono (X : List UInt8) (s : St L) (hs : badF s) :
    ∀ z ∈ support ((progEager B X).run s), badF z.2 := by
  intro z hz
  cases hX : s.cache X with
  | some v => rw [progEager_run_some _ hX] at hz; simp at hz; subst hz; exact hs
  | none =>
    rw [progEager_run_none _ hX] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨h, -, bs, -, rfl⟩ := hz
    simpa [badF, putAll_bad, put_bad] using hs

theorem baseB_mono (t : (ExtSpec L).Domain) (s : St L) (hs : badF s) :
    ∀ z ∈ support ((baseB (hashEager B) (progEager B) t).run s), badF z.2 := by
  intro z hz
  rcases t with ((k | X) | X) | q
  · change z ∈ support ((unifB k).run s) at hz
    rw [unifB_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · exact hashEager_mono B X s hs z hz
  · exact progEager_mono B X s hs z hz
  · change z ∈ support ((logB q).run s) at hz
    rw [logB_run] at hz
    simp at hz; subst hz; exact hs

theorem outer3_mono (n d : ℕ) (t : (ForgerOracles L).Domain) (s : St L) (hs : badF s) :
    ∀ z ∈ support ((outerB (hashEager B) (progEager B) (signEager n d) t).run s), badF z.2 := by
  rcases t with t | M
  · exact baseB_mono B (.inl (.inl t)) s hs
  · exact Relational.forall_mem_support_simulateQ_run_of_bad _ badF
      (fun t s hs => baseB_mono B t s hs) _ hs

end Mono

theorem run_eval (H : QueryImpl (hashSpec L) (StateT (St L) ProbComp)) (P : St L → Prop)
    (hH : ∀ X s, P s → ∀ z ∈ support ((H X).run s), P z.2 ∧ CExt s z.2 ∧ z.2.cache X = some z.1)
    {α : Type} (oa : OracleComp (hashSpec L) α) :
    ∀ s, P s → ∀ z ∈ support ((simulateQ H oa).run s), P z.2 ∧ CExt s z.2 ∧
      ∀ f : List UInt8 → Vector UInt8 L, (∀ X v, z.2.cache X = some v → f X = v) →
        z.1 = simulateQ (fun X => (pure (f X) : Id (Vector UInt8 L))) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, fun _ _ h => h, fun _ _ => rfl⟩
  | query_bind t k ih =>
    intro s hs z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨h1, h2, h3⟩ := hH t s hs y hy
    obtain ⟨i1, i2, i3⟩ := ih y.1 y.2 h1 z hz
    refine ⟨i1, h2.trans i2, fun f hf => ?_⟩
    have hft : f t = y.1 := hf t y.1 (i2 _ _ h3)
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    rw [i3 f hf]
    change _ = simulateQ _ (k (f t))
    rw [hft]

theorem hashEager_eval_hyp (B : ℕ) (X : List UInt8) (s : St L) (hI : Inv3 B s) :
    ∀ z ∈ support ((hashEager B X).run s), Inv3 B z.2 ∧ CExt s z.2 ∧ z.2.cache X = some z.1 :=
  fun z hz => by
    obtain ⟨h1, h2, -, h4, -⟩ := hashEager_supp B X s hI z hz
    exact ⟨h1, h2, h4⟩

def cacheFn (s : St L) (X : List UInt8) : Vector UInt8 L := (s.cache X).getD (Vector.replicate L 0)

theorem cacheFn_of_cache {s : St L} {X : List UInt8} {v : Vector UInt8 L} (h : s.cache X = some v) :
    cacheFn s X = v := by simp [cacheFn, h]

theorem ALe.refl_eq {α : Type} (mx : ProbComp α) : ALe mx mx (fun a b => a = b) 0 :=
  fun _ _ _ h12 => by rw [add_zero]; exact wp_mono mx fun a => h12 a a rfl

noncomputable def sigCont (L n : ℕ) (salt : Vector UInt8 L) (y : Vector UInt8 L × (Table L × ℕ)) :
    Option (ℕ × ℕ) × ℕ → ProbComp (List UInt8 × (Table L × ℕ))
  | (some (x, yy), t) => program L n yy salt.toList >>= fun p =>
      pure ((I2OSP(x, modulusLength n)).getD [], (y.2.1 ++ [(mPrime y.1 salt, p.1, none)] ++
        mgfEntries p.2, t))
  | (none, t) => pure ([], (y.2.1, t))

theorem signImpl_run (L n e yStar : ℕ) (M : List UInt8) (T : Table L × ℕ) :
    (signImpl L n e yStar M).run T = ($ᵗ Vector UInt8 L : ProbComp _) >>= fun salt =>
      (hashImpl L n e yStar M).run T >>= fun y => sampleRep n e 1 y.2.2 >>= sigCont L n salt y := by
  simp only [signImpl, StateT.run_bind, OracleComp.liftM_run_StateT, bind_assoc, pure_bind]
  refine bind_congr fun salt => bind_congr fun y => ?_
  simp only [StateT.run_get, pure_bind]
  refine bind_congr fun o => ?_
  rcases o with ⟨_ | ⟨x, yy⟩, t⟩
  · simp [sigCont]
  · simp [sigCont, mPrime]

section Sign

variable (n e d yStar : ℕ) (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n)
  (hsize : bits n ≤ 16384) (hn : 0 < n) (hinv : ∀ x < n, Nat.powMod (Nat.powMod x e n) d n = x)

noncomputable def signRest (M : List UInt8) (salt : Vector UInt8 L) (y : Vector UInt8 L × St L) :
    ProbComp (List UInt8 × St L) :=
  (progEager (mgfBlocks L n) (mPrime y.1 salt)).run y.2 >>= fun p =>
    (simulateQ (hashEager (mgfBlocks L n)) (pssSignWith hq ⟨n, d⟩ salt.toList M)).run p.2 >>=
      fun q => (logB (M, y.1)).run q.2 >>= fun r => (pure (q.1, r.2) : ProbComp _)

include hL hbits hsize hn hinv in
theorem ale_sign_salt (M : List UInt8) (mH : Vector UInt8 L) (s : St L) (T : Table L × ℕ)
    (hR : TRel n e yStar s T) (hM : s.cache M = some mH) (salt : Vector UInt8 L)
    (hfresh : s.cache (mPrime mH salt) = none) (hinj1 : RepOk n e 1) :
    ALe (signRest n d M salt (mH, s)) (sampleRep n e 1 T.2 >>= sigCont L n salt (mH, T))
      (RelE noTries badF (TRel n e yStar)) ((s.maxCandidates : ℝ≥0∞) / 2 ^ (8 * L)) := by
  classical
  obtain ⟨T, t⟩ := T
  obtain ⟨hT, hI⟩ := hR
  have hnL := hn_of_bits hbits
  set B := mgfBlocks L n
  have hsalt : salt.toList.length = L := by simp
  set G : Vector UInt8 L × List (List UInt8 × Vector UInt8 L) → ProbComp (List UInt8 × St L) :=
    fun o => (simulateQ (hashEager B) (pssSignWith hq ⟨n, d⟩ salt.toList M)).run
      ((s.put (mPrime mH salt) o.1).putAll o.2) >>= fun q => (logB (M, mH)).run q.2 >>= fun r =>
        (pure (q.1, r.2) : ProbComp _) with hG
  set X₁ : ProbComp (Vector UInt8 L × (List UInt8 × St L)) :=
    ($ᵗ Vector UInt8 L : ProbComp _) >>= fun h => sampleBlocks L B >>= fun bs =>
      (fun r => (h, r)) <$> G (h, blockEntries h bs) with hX₁
  have hK : signRest n d M salt (mH, s) = Prod.snd <$> X₁ := by
    simp only [signRest]
    rw [progEager_run_none _ hfresh, hX₁, hG]
    simp only [map_bind, bind_assoc, pure_bind, map_pure]
    rfl
  have hprog := ale_prog (n := n) e 1 hn hL hbits hsalt hinj1
    (fun _ o => (fun r => (o.1, r)) <$> G o) (sigCont L n salt (mH, (T, t)))
    (fun x _ t' p => pure ((I2OSP(x, modulusLength n)).getD [],
      (T ++ [((mPrime mH salt), p.1, none)] ++ mgfEntries p.2, t'))) (fun x y t' => rfl)
    (fun b => noTries b.2) (fun b hb => by
      simp only [sigCont, support_pure, Set.mem_singleton_iff] at hb
      subst hb; rfl)
    (fun a b => s.seedHit a.1 ∨ RelB badF (TRel n e yStar) a.2 b) 0 t
    (fun x hx t' o ho => by
      by_cases hs : s.seedHit o.1
      · refine ALe.of_left fun a ha b => Or.inr (Or.inl ?_)
        simp only [support_map, Set.mem_image] at ha
        obtain ⟨r, -, rfl⟩ := ha
        exact hs
      · refine ALe.of_support fun a ha b hb => Or.inr (Or.inr (Or.inr ?_))
        simp only [support_map, Set.mem_image] at ha
        obtain ⟨r, hr, rfl⟩ := ha
        simp only [support_pure, Set.mem_singleton_iff] at hb
        subst hb
        obtain ⟨u, rfl⟩ := mem_support_program ho
        set y := repOf n e 1 x.val
        set o := programWith L n y salt.toList u
        have hy : validRep n y = true := hx
        have hblk : o.2 = blockEntries o.1 ((List.range B).map (Program.pBlock L n y salt.toList u)) :=
          programWith_eq_blockEntries L n y salt.toList u
        obtain ⟨p1, p2, -, p4, -, -⟩ := prog_facts B hI hfresh (isMPrime_mPrime _ _) o.1
          (length_programWith_blocks L n y salt.toList u)
        rw [← hblk] at p1 p2 p4
        set p₂ := (s.put (mPrime mH salt) o.1).putAll o.2
        have hM₂ : p₂.cache M = some mH := p2 _ _ hM
        have hTab := hT.prog hL hsize (by simp [mPrime]; omega) y salt.toList u hs none
          (fun _ _ h => by cases h) (s.log ++ [(M, mH)]) (List.prefix_append _ _)
          (fun _ => ⟨(M, mH), by simp, salt, rfl⟩)
        have hblk' := lookup_prog_blocks hT.cache hL hsize (X := (mPrime mH salt)) (by simp [mPrime]; omega)
          y salt.toList u hs none
        simp only [hG, mem_support_bind_iff, logB_run, support_pure, Set.mem_singleton_iff] at hr
        obtain ⟨q, hq, r', hr', rfl⟩ := hr
        subst hr'
        have hq2 : q.2 = p₂ := pss_cached n d salt M hL hnL p₂ p1 hM₂ p4 q hq
        obtain ⟨-, -, hq1⟩ := run_eval (hashEager B) (Inv3 B) (fun X s hs => hashEager_eval_hyp B X s hs)
          _ p₂ p1 q hq
        have hσ := hq1 (cacheFn p₂) fun X v hX => by rw [hq2] at hX; exact cacheFn_of_cache hX
        rw [← pssSignWith_eq_simulateQ (m := Id) (fun X => (pure (cacheFn p₂ X) : Id _))] at hσ
        have hcM : cacheFn p₂ M = mH := cacheFn_of_cache hM₂
        have henc := Program.encode_of_answers hL hbits hsize hsalt (cacheFn p₂) M o.1
          (o.2.map Prod.snd) (by simp [o, programWith_snd])
          (by rw [hcM]; exact cacheFn_of_cache p4)
          (fun c hc => by
            have hmem : (blockPt o.1 c, Program.pBlock L n y salt.toList u c) ∈ o.2 := by
              rw [programWith_snd]; exact List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩
            have h1 := hblk' _ hmem
            rw [← hTab.cache] at h1
            have h2 : p₂.cache (blockPt o.1 c) = some (Program.pBlock L n y salt.toList u c) := h1
            rw [cacheFn_of_cache h2]
            simp [o, programWith_snd])
        have hem := Program.emOf_programWith hL hbits hy hsalt u
        have hos := Program.os2ip_pEM hL hbits hy
        simp only [Program.pEM] at hos
        have hpow : Nat.powMod y d n = x.val := by
          have hlt : Nat.powMod x.val e n < n := by rw [Nat.powMod_def]; exact Nat.mod_lt _ hn
          simp only [y, repOf, one_mul, Nat.mod_eq_of_lt hlt]
          exact hinv _ (by have := x.isLt; omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [hσ]
          simp only [pssSignWith]
          rw [Program.emsaPssEncodeWith_pure (m := Id), henc, hem]
          show (I2OSP(Nat.powMod (os2ip ((I2OSP(y, emLen n)).getD [])) d n,
            modulusLength n)).getD [] = _
          rw [hos, hpow]
        · rw [hq2]
          exact hTab.of_eq rfl (by simp [p₂, putAll_log, put_log])
        · rw [hq2]; exact p1)
  rw [hK, ← id_map (sampleRep n e 1 (T, t).2 >>= sigCont L n salt (mH, (T, t)))]
  have hprog' := hprog.mono (Rel' := fun a b => s.seedHit a.1 ∨
      (noTries b.2 ∨ RelB badF (TRel n e yStar) a.2 b)) (fun a b h => by
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)) le_rfl
  have hslack := (hprog'.slack (E := fun a => s.seedHit a.1)).map (f₁ := Prod.snd) (f₂ := id)
    (R := RelE noTries badF (TRel n e yStar)) fun a b h => h
  refine hslack.mono (fun _ _ h => h) ?_
  rw [zero_add]
  have hpr : Pr{let a ← X₁}[s.seedHit a.1] = Pr{let h ← ($ᵗ Vector UInt8 L : ProbComp _)}[s.seedHit h] := by
    rw [prEvent_eq_wp_indicator, prEvent_eq_wp_indicator, hX₁, wp_bind]
    congr 1; funext h
    rw [wp_congr_of_support _ (g := fun _ => if s.seedHit h then 1 else 0), wp_const]
    intro a ha
    simp only [mem_support_bind_iff, support_map, Set.mem_image] at ha
    obtain ⟨bs, -, r, -, rfl⟩ := ha
    rfl
  rw [hpr]
  exact prEvent_seedHit s hI.1

theorem prEvent_salt_hit (s : St L) (hD : Dom s) (mH : Vector UInt8 L) :
    Pr{let salt ← ($ᵗ Vector UInt8 L : ProbComp _)}[(s.cache (mPrime mH salt)).isSome] ≤
      (s.maxCandidates : ℝ≥0∞) / 2 ^ (8 * L) := by
  refine prEvent_candidate s saltOf (le_max_right _ _) _ ?_
  intro salt hs
  refine ⟨_, hD _ hs, ?_⟩
  rw [saltOf, ite_eq_left (isMPrime_mPrime _ _)]
  simp [mPrime, toBlock_toList]

include hL hbits hsize hn hinv in
theorem ale_sign (hinjY : RepOk n e yStar) (hinj1 : RepOk n e 1)
    (M : List UInt8) (s : St L) (T : Table L × ℕ) (hR : TRel n e yStar s T) (S : ℕ)
    (hS : s.maxCandidates + 2 ≤ S) :
    ALe ((simulateQ (baseB (hashEager (mgfBlocks L n)) (progEager (mgfBlocks L n)))
        (signEager n d M)).run s) ((signImpl L n e yStar M).run T)
      (RelE noTries badF (TRel n e yStar)) (2 * ((S : ℝ≥0∞) / 2 ^ (8 * L))) := by
  classical
  have hnL := hn_of_bits hbits
  set B := mgfBlocks L n
  set δ : ℝ≥0∞ := (S : ℝ≥0∞) / 2 ^ (8 * L)
  rw [signEager_run n d hL hnL, signImpl_run]
  refine ALe.congr_left (mx := (hashEager B M).run s >>= fun y =>
    ($ᵗ Vector UInt8 L : ProbComp _) >>= fun salt => signRest n d M salt y) ?_
    (EvalDistEq.bind_bind_swap _ _ _)
  refine ALe.congr_right ?_ (EvalDistEq.bind_bind_swap _ _ _)
  have h₀ := ale_hash hL hbits hsize hn hinjY M s T hR
  refine (ALe.bind_const (ε' := 2 * δ) h₀ fun z hz w _ hzw => ?_).mono (fun _ _ h => h)
    (by rw [zero_add])
  by_cases hzb : badF z.2
  · refine (ALe.of_left fun a ha b => Or.inr (Or.inl ?_)).mono (fun _ _ h => h) zero_le
    simp only [signRest, mem_support_bind_iff, logB_run, support_pure,
      Set.mem_singleton_iff] at ha
    obtain ⟨salt, -, p, hp, q, hq, r, hr, rfl⟩ := ha
    subst hr
    have hp' := progEager_mono B _ z.2 hzb p hp
    exact Relational.forall_mem_support_simulateQ_run_of_bad _ badF
      (fun t s hs => hashEager_mono B t s hs) _ hp' q hq
  rcases hzw with hesc | hzw | ⟨h1, h2⟩
  ·
    refine (ALe.of_right fun b hb a => Or.inl ?_).mono (fun _ _ h => h) zero_le
    have hw0 : w.2.2 = 0 := hesc
    simp only [mem_support_bind_iff, hw0, sampleRep, support_pure, Set.mem_singleton_iff] at hb
    obtain ⟨salt, -, o, rfl, hb⟩ := hb
    simp only [sigCont, support_pure, Set.mem_singleton_iff] at hb
    subst hb; rfl
  · exact absurd hzw hzb
  obtain ⟨-, -, -, hzM, hzk, -⟩ := hashEager_supp B M s hR.2 z hz
  have hk : z.2.maxCandidates ≤ S := by omega
  have hw : w = (z.1, w.2) := Prod.ext h1.symm rfl
  rw [hw]
  have hb := ALe.bind (ε₁ := fun salt =>
      (if (z.2.cache (mPrime z.1 salt)).isSome then 1 else 0) +
        (z.2.maxCandidates : ℝ≥0∞) / 2 ^ (8 * L))
    (f := fun salt => signRest n d M salt z)
    (g := fun salt => sampleRep n e 1 (z.1, w.2).2.2 >>= sigCont L n salt (z.1, w.2))
    (R := RelE noTries badF (TRel n e yStar)) (ALe.refl_eq ($ᵗ Vector UInt8 L : ProbComp _))
    fun a _ b _ hab => by
      subst hab
      cases hc : z.2.cache (mPrime z.1 a) with
      | some v => exact (ALe.one _ _ _).mono (fun _ _ h => h) (by simp)
      | none =>
        exact (ale_sign_salt n e d yStar hL hbits hsize hn hinv M z.1 z.2 w.2 h2 hzM a hc hinj1).mono
          (fun _ _ h => h) (by simp)
  refine hb.mono (fun _ _ h => h) ?_
  rw [zero_add, wp_add, wp_const, ← prEvent_eq_wp_indicator]
  have hkd : (z.2.maxCandidates : ℝ≥0∞) / 2 ^ (8 * L) ≤ δ :=
    ENNReal.div_le_div_right (by exact_mod_cast hk) _
  calc _ ≤ δ + δ := by
        gcongr
        exact (prEvent_salt_hit z.2 h2.2.1 z.1).trans hkd
    _ = _ := by ring

end Sign

end RsaPss.Proofs.Euf
