module

import all RsaPss.Proofs.Euf.Count
import all RsaPss.Proofs.Euf.SwapGame
import VCVio.OracleComp.Constructions.SampleableType.Measure

open OracleSpec OracleComp
open Spec.Modarith Spec.Notation
open scoped ENNReal

namespace RsaPss.Proofs.Euf

open Reduction

variable {L : ℕ}

theorem card_uint8 : Fintype.card UInt8 = 256 := by
  rw [Fintype.card_congr (⟨UInt8.toFin, UInt8.ofFin, fun x => by simp, fun x => by simp⟩ :
    UInt8 ≃ Fin 256)]
  simp

theorem card_block : Fintype.card (Vector UInt8 L) = 2 ^ (8 * L) := by
  rw [Fintype.card_congr (arrayVectorEquivFin UInt8 L), Fintype.card_fun, card_uint8,
    Fintype.card_fin, pow_mul]
  norm_num

theorem prEvent_uniform_mem (l : List (Vector UInt8 L)) :
    Pr{let v ← ($ᵗ Vector UInt8 L : ProbComp _)}[v ∈ l] ≤ (l.length : ℝ≥0∞) / 2 ^ (8 * L) := by
  classical
  rw [SampleableType.prEvent_uniformSample, card_block]
  have h1 : (Finset.univ.filter (· ∈ l)) ⊆ l.toFinset := by intro x; simp
  have h2 := (Finset.card_le_card h1).trans (List.toFinset_card_le l)
  push_cast
  gcongr

theorem support_inv {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (P : σ → Prop)
    (h : ∀ t s, P s → ∀ z ∈ support ((impl t).run s), P z.2) {α : Type} (oa : OracleComp spec α) :
    ∀ s, P s → ∀ z ∈ support ((simulateQ impl oa).run s), P z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s hs z hz; simp at hz; subst hz; exact hs
  | query_bind t k ih =>
    intro s hs z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact ih y.1 y.2 (h t s hs y hy) z hz

def CExt (s s' : St L) : Prop := ∀ X v, s.cache X = some v → s'.cache X = some v

theorem CExt.trans {s₁ s₂ s₃ : St L} (h₁ : CExt s₁ s₂) (h₂ : CExt s₂ s₃) : CExt s₁ s₃ :=
  fun X v h => h₂ X v (h₁ X v h)

def Good1 (s : St L) : Prop :=
  (∀ X, (s.cache X).isSome → X ∈ s.keys) ∧
    ∀ X Y v, s.cache X = some v → s.cache Y = some v → X = Y

def LogOK (s : St L) : Prop := ∀ q ∈ s.log, s.cache q.1 = some q.2

theorem good1_put {s : St L} (hs : Good1 s) {X : List UInt8} (hX : s.cache X = none)
    {v : Vector UInt8 L} (hv : v ∉ s.keys.filterMap fun Y => s.cache Y) : Good1 (s.put X v) := by
  have hc := put_cache_of_none hX v
  have hk : (s.put X v).keys = s.keys ++ [X] := by simp [St.put, hX]
  refine ⟨fun Y hY => ?_, fun Y Z u hY hZ => ?_⟩
  · rw [hk]
    rw [hc] at hY
    by_cases hYX : Y = X
    · simp [hYX]
    · rw [QueryCache.cacheQuery_of_ne _ _ hYX] at hY
      simp [hs.1 Y hY]
  · rw [hc] at hY hZ
    have hmem : ∀ W, W ≠ X → s.cache W = some v → False := fun W _ hW =>
      hv (List.mem_filterMap.2 ⟨W, hs.1 W (by simp [hW]), hW⟩)
    by_cases hYX : Y = X <;> by_cases hZX : Z = X
    · rw [hYX, hZX]
    · subst hYX
      rw [QueryCache.cacheQuery_self] at hY
      cases hY
      rw [QueryCache.cacheQuery_of_ne _ _ hZX] at hZ
      exact (hmem Z hZX hZ).elim
    · subst hZX
      rw [QueryCache.cacheQuery_self] at hZ
      cases hZ
      rw [QueryCache.cacheQuery_of_ne _ _ hYX] at hY
      exact (hmem Y hYX hY).elim
    · rw [QueryCache.cacheQuery_of_ne _ _ hYX] at hY
      rw [QueryCache.cacheQuery_of_ne _ _ hZX] at hZ
      exact hs.2 _ _ _ hY hZ

theorem hashLazy_good (X : List UInt8) (s : St L) (hs : Good1 s) :
    Pr{let z ← (hashLazy X).run s}[¬ Good1 z.2] ≤ (s.keys.length : ℝ≥0∞) / 2 ^ (8 * L) := by
  cases hX : s.cache X with
  | some v =>
    rw [hashLazy_run_some hX, prEvent_eq_zero_of_forall_mem_support _ _ (by simpa using hs)]
    exact zero_le
  | none =>
    rw [hashLazy_run_none hX, bind_pure_comp, prEvent_map]
    refine (prEvent_mono _ _ (fun v => v ∈ s.keys.filterMap fun Y => s.cache Y)
      fun v hv => by
        by_contra h
        exact hv (good1_put hs hX h)).trans ?_
    refine (prEvent_uniform_mem _).trans ?_
    gcongr
    exact List.length_filterMap_le _ _

theorem hashLazy_ext (X : List UInt8) (s : St L) :
    ∀ z ∈ support ((hashLazy X).run s), CExt s z.2 ∧ z.2.log = s.log ∧
      z.2.cache X = some z.1 ∧ z.2.keys.length ≤ s.keys.length + 1 := by
  intro z hz
  cases hX : s.cache X with
  | some v =>
    rw [hashLazy_run_some hX] at hz
    simp at hz; subst hz
    exact ⟨fun _ _ h => h, rfl, hX, Nat.le_succ _⟩
  | none =>
    rw [hashLazy_run_none hX] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨v, -, rfl⟩ := hz
    refine ⟨fun Y u hY => ?_, put_log _ _ _, ?_, by simp [St.put, hX]⟩
    · rw [put_cache_of_none hX]
      have hYX : Y ≠ X := by rintro rfl; rw [hX] at hY; cases hY
      rw [QueryCache.cacheQuery_of_ne _ _ hYX]; exact hY
    · rw [put_cache_of_none hX, QueryCache.cacheQuery_self]

def wE : (ExtSpec L).Domain → ℕ
  | .inl (.inl (.inl _)) => 0
  | .inl (.inl (.inr _)) => 1
  | .inl (.inr _) => 1
  | .inr _ => 0

theorem unifB_run (k : ℕ) (s : St L) :
    (unifB (L := L) k).run s = (fun u => (u, s)) <$> (liftM (unifSpec.query k) : ProbComp _) := by
  simp [unifB]

theorem logB_run (q : List UInt8 × Vector UInt8 L) (s : St L) :
    (logB q).run s = pure ((), { s with log := s.log ++ [q] }) := by
  simp [logB]

theorem baseLazy_supp (t : (ExtSpec L).Domain) (s : St L) :
    ∀ z ∈ support ((baseB hashLazy progLazy t).run s), CExt s z.2 ∧
      z.2.keys.length ≤ s.keys.length + wE t ∧ (Good1 s → wE t = 0 → Good1 z.2) := by
  intro z hz
  rcases t with ((k | X) | X) | q
  · change z ∈ support ((unifB k).run s) at hz
    rw [unifB_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨fun _ _ h => h, by simp [wE], fun h _ => h⟩
  · obtain ⟨h1, -, -, h4⟩ := hashLazy_ext X s z hz
    exact ⟨h1, by simpa [wE] using h4, fun _ h => by simp [wE] at h⟩
  · obtain ⟨h1, -, -, h4⟩ := hashLazy_ext X s z hz
    exact ⟨h1, by simpa [wE] using h4, fun _ h => by simp [wE] at h⟩
  · change z ∈ support ((logB q).run s) at hz
    rw [logB_run] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ h => h, by simp [wE], fun h _ => h⟩

theorem baseLazy_step (t : (ExtSpec L).Domain) (s : St L) (hs : Good1 s) :
    Pr{let z ← (baseB hashLazy progLazy t).run s}[¬ Good1 z.2] ≤
      wE t * ((s.keys.length : ℝ≥0∞) / 2 ^ (8 * L)) := by
  rcases t with ((k | X) | X) | q
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz =>
      not_not.2 ((baseLazy_supp _ s z hz).2.2 hs rfl)]
    exact zero_le
  · change Pr{let z ← (hashLazy X).run s}[¬ Good1 z.2] ≤ _
    simpa [wE] using hashLazy_good X s hs
  · change Pr{let z ← (hashLazy X).run s}[¬ Good1 z.2] ≤ _
    simpa [wE] using hashLazy_good X s hs
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz =>
      not_not.2 ((baseLazy_supp _ s z hz).2.2 hs rfl)]
    exact zero_le

theorem WBound.zero {ι : Type} {spec : OracleSpec ι} {α : Type} (w g : ι → ℕ)
    (h : ∀ t, w t = 0 ∧ g t = 0) (oa : OracleComp spec α) : WBound w g oa 0 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rw [WBound, isQueryBound_query_bind_iff]
    exact ⟨⟨(h t).1.le, (h t).2.le⟩, fun u => by simpa [(h t).1, (h t).2] using ih u⟩

theorem wbound_unifE {α : Type} (p : ProbComp α) : WBound wE wE (unifE (L := L) p) 0 0 := by
  unfold unifE
  exact WBound.simulateQ (spec := unifSpec) (fun _ => 0) (fun _ => 0) wE wE
    (fun k => liftM ((ExtSpec L).query (.inl (.inl (.inl k)))))
    (fun k => WBound.query (spec := ExtSpec L) wE wE (.inl (.inl (.inl k))) le_rfl le_rfl) p
    (WBound.zero _ _ (fun _ => ⟨rfl, rfl⟩) p)

theorem wbound_hashE (X : List UInt8) : WBound wE wE (hashE (L := L) X) 1 1 :=
  WBound.query (spec := ExtSpec L) wE wE _ le_rfl le_rfl

theorem pssSignWith_hashE (n d : ℕ) (salt M : List UInt8) :
    pssSignWith (hashE (L := L)) ⟨n, d⟩ salt M = simulateQ (fun X => hashE X) (pssSignWith hq ⟨n, d⟩ salt M) :=
  pssSignWith_eq_simulateQ (m := OracleComp (ExtSpec L)) (fun X => hashE X) ⟨n, d⟩ salt M

private def pairs (k m : ℕ) : ℕ := k * m + m.choose 2

private theorem pairs_add (k a b : ℕ) :
    pairs k (a + b) = pairs k a + pairs (k + a) b := by
  induction b with
  | zero => simp [pairs]
  | succ b ih =>
    simp only [pairs, Nat.add_succ, Nat.choose_succ_succ _ 1, Nat.choose_one_right] at ih ⊢
    simp only [Nat.succ_eq_add_one]
    nlinarith

private theorem birthday_le {ι : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT (St L) ProbComp)) (w : ι → ℕ)
    (hstep : ∀ t s, Good1 s →
      Pr{let z ← (impl t).run s}[¬ Good1 z.2] ≤ (pairs s.keys.length (w t) : ℝ≥0∞) / 2 ^ (8 * L))
    (hsize : ∀ t s, ∀ z ∈ support ((impl t).run s), z.2.keys.length ≤ s.keys.length + w t)
    {α : Type} (oa : OracleComp spec α) :
    ∀ {m : ℕ}, WBound w w oa m m → ∀ s, Good1 s →
      Pr{let z ← (simulateQ impl oa).run s}[¬ Good1 z.2] ≤
        (pairs s.keys.length m : ℝ≥0∞) / 2 ^ (8 * L) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro m _ s hs
    rw [prEvent_eq_zero_of_forall_mem_support _ _ (by simp [hs])]
    exact zero_le
  | query_bind t k ih =>
    intro m hb s hs
    rw [WBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨⟨hw, -⟩, hk⟩ := hb
    have heq : pairs s.keys.length m =
        pairs s.keys.length (w t) + pairs (s.keys.length + w t) (m - w t) := by
      rw [← pairs_add, Nat.add_sub_of_le hw]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    rw [heq, Nat.cast_add, ENNReal.add_div]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => ¬ Good1 z.2) _ ?_).trans
      (add_le_add (hstep t s hs) le_rfl)
    intro z hz hgood
    refine (ih z.1 (hk z.1) z.2 (not_not.1 hgood)).trans ?_
    have := hsize t s z hz
    unfold pairs
    gcongr

theorem simulateQ_baseB_pssSign (H : QueryImpl (hashSpec L) (StateT (St L) ProbComp))
    (P : QueryImpl (progSpec L) (StateT (St L) ProbComp)) (n d : ℕ) (salt M : List UInt8) :
    simulateQ (baseB H P) (pssSignWith hashE ⟨n, d⟩ salt M) =
      simulateQ H (pssSignWith hq ⟨n, d⟩ salt M) := by
  rw [pssSignWith_hashE, ← QueryImpl.simulateQ_compose]
  congr 1
  ext X
  simp

theorem signLazy_once (n d : ℕ) (M : List UInt8) (hL : 0 < L)
    (hn : ¬ Spec.ceilDiv (bits n - 1) 8 < L + L + 2) :
    ∃ oa : OracleComp (ExtSpec L) (List UInt8),
      simulateQ (baseB hashLazy progLazy) (signLazy n d M) =
        simulateQ (baseB hashLazy progLazy) oa ∧
      WBound wE wE oa (mgfBlocks L n + 2) (mgfBlocks L n + 2) := by
  choose K hK hKb using fun salt : Vector UInt8 L => sign_split n d salt M hL hn
  refine ⟨(do
    let salt ← unifE ($ᵗ Vector UInt8 L)
    let mH ← hashE M
    let h ← hashE (mPrime mH salt)
    let σ ← simulateQ (fun X => hashE X) (K salt mH h)
    logE M mH
    pure σ), ?_, ?_⟩
  · have hf : ∀ oa : OracleComp (hashSpec L) (List UInt8),
        simulateQ (baseB hashLazy progLazy) (simulateQ (fun X => hashE X) oa) =
          simulateQ hashLazy oa := by
      intro oa
      rw [← QueryImpl.simulateQ_compose]
      congr 1
      ext X
      simp
    simp only [signLazy, simulateQ_bind, simulateQ_hashE, simulateQ_baseB_pssSign, hf]
    refine bind_congr fun salt => ?_
    simp only [hK, simulateQ_bind, hq, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, bind_assoc]
    exact hashLazy_twice M (fun x x₁ => do
      let h ← hashLazy (mPrime x₁ salt)
      let σ ← simulateQ hashLazy (K salt x₁ h)
      simulateQ (baseB hashLazy progLazy) (logE M x)
      simulateQ (baseB hashLazy progLazy) (pure σ))
  · have hk := fun salt mH h => WBound.simulateQ (fun _ => 1) (fun _ => 1) wE wE
      (fun X => hashE X) (fun X => wbound_hashE X) _
      (hKb salt (fun _ => 1) (fun _ => 1) 1 1 mH h fun _ _ => ⟨le_rfl, le_rfl⟩)
    have := WBound.bind wE wE (wbound_unifE ($ᵗ Vector UInt8 L)) fun salt =>
      WBound.bind wE wE (wbound_hashE M) fun mH =>
      WBound.bind wE wE (wbound_hashE (mPrime mH salt)) fun h =>
      WBound.bind wE wE (hk salt mH h) fun σ =>
      WBound.bind wE wE (WBound.query (spec := ExtSpec L) wE wE (.inr (M, mH)) (M := 0) (G := 0)
        le_rfl le_rfl) fun _ => WBound.pure wE wE σ 0 0
    exact WBound.mono _ _ _ (by omega) (by omega) this

theorem hashLazy_sim_ext {α : Type} (oa : OracleComp (hashSpec L) α) (s : St L) :
    ∀ z ∈ support ((simulateQ hashLazy oa).run s), CExt s z.2 ∧ z.2.log = s.log :=
  support_inv hashLazy (fun s' => CExt s s' ∧ s'.log = s.log)
    (fun t s' h z hz => by
      obtain ⟨h1, h2, -⟩ := hashLazy_ext t s' z hz
      exact ⟨h.1.trans h1, h2.trans h.2⟩) oa s ⟨fun _ _ h => h, rfl⟩

theorem signLazy_logOK (n d : ℕ) (M : List UInt8) (s : St L) (hs : LogOK s) :
    ∀ z ∈ support ((simulateQ (baseB hashLazy progLazy) (signLazy n d M)).run s), LogOK z.2 := by
  intro z hz
  simp only [signLazy, simulateQ_bind, simulateQ_hashE, simulateQ_logE, simulateQ_pure,
    simulateQ_baseB_pssSign, StateT.run_bind, run_simulateQ_unifE] at hz
  simp only [logB_run, StateT.run_pure, pure_bind, bind_map_left, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨salt, -, y1, hy1, y2, hy2, rfl⟩ := hz
  obtain ⟨h1, h1l, h1M, -⟩ := hashLazy_ext M s y1 hy1
  obtain ⟨h2, h2l⟩ := hashLazy_sim_ext _ y1.2 y2 hy2
  intro q hq
  simp only [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · rw [h2l, h1l] at hq
    exact h2 _ _ (h1 _ _ (hs q hq))
  · exact h2 _ _ h1M

def wO (B : ℕ) : (ForgerOracles L).Domain → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => B + 2

def wV : (unifSpec + hashSpec L).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem wbound_liftL (B : ℕ) {α : Type} (oa : OracleComp (unifSpec + hashSpec L) α) {M : ℕ}
    (h : WBound (wV (L := L)) wV oa M M) : WBound (wO (L := L) B) (wO B) (liftL oa) M M := by
  unfold liftL
  exact WBound.simulateQ wV wV (wO B) (wO B) _ (fun t => by
    rcases t with k | X
    · exact WBound.query (spec := ForgerOracles L) (wO B) (wO B) (.inl (.inl k)) le_rfl le_rfl
    · exact WBound.query (spec := ForgerOracles L) (wO B) (wO B) (.inl (.inr X)) le_rfl le_rfl) oa h

theorem wbound_hashQuery_sim {α : Type} (oa : OracleComp (hashSpec L) α) {M : ℕ}
    (h : WBound (fun _ => 1) (fun _ => 1) oa M M) :
    WBound (wV (L := L)) wV (simulateQ (fun X => hashQuery X) oa) M M :=
  WBound.simulateQ _ _ wV wV _
    (fun X => WBound.query (spec := unifSpec + hashSpec L) wV wV (.inr X) le_rfl le_rfl) oa h

theorem wbound_verify (n e : ℕ) (M S : List UInt8) (hL : 0 < L) :
    WBound (fun _ => 1) (fun _ => 1) (pssVerifyWith (hq (L := L)) n e M S L)
      (mgfBlocks L n + 2) (mgfBlocks L n + 2) := by
  obtain ⟨E, R, hE, hR⟩ := verify_split n e M S hL
  rw [hE]
  cases E
  · simp only [Bool.false_eq_true, ite_false]
    have := WBound.bind (fun _ => 1) (fun _ => 1)
      (WBound.query (spec := hashSpec L) (fun _ => 1) (fun _ => 1) M le_rfl le_rfl) fun v =>
      hR (fun _ => 1) (fun _ => 1) 1 1 1 1 (fun _ _ => ⟨le_rfl, le_rfl⟩)
        (fun _ => ⟨le_rfl, le_rfl⟩) v
    exact WBound.mono _ _ _ (by omega) (by omega) this
  · simp only [ite_true]; trivial

def queryBound {L : Nat} {α : Type} (run : OracleComp (ForgerOracles L) α) (qS qH : Nat) : Prop :=
  run.IsQueryBoundP (·.isRight) qS ∧
    run.IsQueryBoundP (fun q => q.elim Sum.isRight (fun _ => false)) qH

theorem wbound_of_queryBound (B : ℕ) {α : Type} (oa : OracleComp (ForgerOracles L) α) :
    ∀ {qS qH : ℕ}, queryBound oa qS qH →
      WBound (wO (L := L) B) (wO B) oa (qH + qS * (B + 2)) (qH + qS * (B + 2)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intros; trivial
  | query_bind t k ih =>
    intro qS qH hQ
    obtain ⟨h1, h2⟩ := hQ
    rw [isQueryBoundP_query_bind_iff] at h1 h2
    rw [WBound, isQueryBound_query_bind_iff]
    rcases t with (k' | X) | M'
    · simp only [Sum.isRight_inl, Sum.elim_inl, Bool.false_eq_true, ite_false] at h1 h2
      refine ⟨⟨by simp [wO], by simp [wO]⟩, fun u => ?_⟩
      exact ih u ⟨h1.2 u, h2.2 u⟩
    · simp only [Sum.isRight_inl, Sum.elim_inl, Sum.isRight_inr, Bool.false_eq_true,
        ite_false, ite_true, not_true, false_or] at h1 h2
      obtain ⟨q, rfl⟩ : ∃ q, qH = q + 1 := ⟨qH - 1, by omega⟩
      refine ⟨⟨by simp only [wO]; omega, by simp only [wO]; omega⟩, fun u => ?_⟩
      have := ih u ⟨h1.2 u, by simpa using h2.2 u⟩
      simp only [wO]
      rw [show q + 1 + qS * (B + 2) - 1 = q + qS * (B + 2) by omega]
      exact this
    · simp only [Sum.isRight_inr, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true,
        not_true, false_or] at h1 h2
      obtain ⟨q, rfl⟩ : ∃ q, qS = q + 1 := ⟨qS - 1, by omega⟩
      refine ⟨⟨by simp only [wO, Nat.succ_mul]; omega, by simp only [wO, Nat.succ_mul]; omega⟩,
        fun u => ?_⟩
      have := ih u ⟨by simpa using h1.2 u, h2.2 u⟩
      simp only [wO]
      rw [show qH + (q + 1) * (B + 2) - (B + 2) = qH + q * (B + 2) by rw [Nat.succ_mul]; omega]
      exact this

section Game1

variable (n d : ℕ) (hL : 0 < L) (hn : ¬ Spec.ceilDiv (bits n - 1) 8 < L + L + 2)
include hL hn

theorem g1_supp (t : (ForgerOracles L).Domain) (s : St L) :
    ∀ z ∈ support ((outerB hashLazy progLazy (signLazy n d) t).run s),
      z.2.keys.length ≤ s.keys.length + wO (mgfBlocks L n) t ∧ (LogOK s → LogOK z.2) := by
  intro z hz
  rcases t with (k | X) | M
  · change z ∈ support ((unifB k).run s) at hz
    rw [unifB_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨by simp [wO], id⟩
  · change z ∈ support ((hashLazy X).run s) at hz
    obtain ⟨h1, h2, -, h4⟩ := hashLazy_ext X s z hz
    exact ⟨by simpa [wO] using h4, fun h q hq => h1 _ _ (h q (h2 ▸ hq))⟩
  · change z ∈ support ((simulateQ (baseB hashLazy progLazy) (signLazy n d M)).run s) at hz
    refine ⟨?_, fun h => signLazy_logOK n d M s h z hz⟩
    obtain ⟨oa, heq, hb⟩ := signLazy_once n d M hL hn
    rw [heq] at hz
    exact size_le_of_wbound wE wE (baseB hashLazy progLazy) (fun s => s.keys.length)
      (fun t s z hz => (baseLazy_supp t s z hz).2.1) oa hb s z hz

private theorem g1_step (t : (ForgerOracles L).Domain) (s : St L) (hs : Good1 s) :
    Pr{let z ← (outerB hashLazy progLazy (signLazy n d) t).run s}[¬ Good1 z.2] ≤
      (pairs s.keys.length (wO (mgfBlocks L n) t) : ℝ≥0∞) / 2 ^ (8 * L) := by
  rcases t with (k | X) | M
  · change Pr{let z ← (baseB hashLazy progLazy (.inl (.inl (.inl k)))).run s}[¬ Good1 z.2] ≤ _
    exact (baseLazy_step _ _ hs).trans (by simp [wE])
  · change Pr{let z ← (hashLazy X).run s}[¬ Good1 z.2] ≤ _
    simpa [wO, pairs] using hashLazy_good X s hs
  · change Pr{let z ← (simulateQ (baseB hashLazy progLazy) (signLazy n d M)).run s}[¬ Good1 z.2] ≤ _
    obtain ⟨oa, heq, hb⟩ := signLazy_once n d M hL hn
    rw [heq]
    refine birthday_le (baseB hashLazy progLazy) wE (fun t s hs => ?_)
      (fun t s z hz => (baseLazy_supp t s z hz).2.1) oa hb s hs
    refine (baseLazy_step t s hs).trans ?_
    rw [← mul_div_assoc]
    unfold pairs
    rw [Nat.cast_add, Nat.cast_mul, mul_comm]
    exact ENNReal.div_le_div_right le_self_add _

omit hn in
theorem wbound_gameO {G : ProbComp RsaKey} (adv : SignatureAlg.UnforgeableAdversary (scheme L G))
    (e qS qH : ℕ) (hQ : queryBound (adv.main ⟨n, e⟩) qS qH) :
    WBound (wO (L := L) (mgfBlocks L n)) (wO (mgfBlocks L n)) (gameO adv ⟨n, e⟩)
      (qH + qS * (mgfBlocks L n + 2) + (mgfBlocks L n + 3))
      (qH + qS * (mgfBlocks L n + 2) + (mgfBlocks L n + 3)) := by
  unfold gameO
  have hv : ∀ MS : List UInt8 × List UInt8, WBound (wO (L := L) (mgfBlocks L n)) (wO (mgfBlocks L n))
      (liftL ((scheme L G).verify ⟨n, e⟩ MS.1 MS.2)) (mgfBlocks L n + 2) (mgfBlocks L n + 2) := by
    intro MS
    refine wbound_liftL _ _ ?_
    change WBound wV wV (pssVerifyWith hashQuery n e MS.1 MS.2 L) _ _
    rw [pssVerifyWith_eq_simulateQ (m := OracleComp (unifSpec + hashSpec L)) (fun X => hashQuery X)]
    exact wbound_hashQuery_sim _ (wbound_verify n e MS.1 MS.2 hL)
  have hh : ∀ M : List UInt8, WBound (wO (L := L) (mgfBlocks L n)) (wO (mgfBlocks L n))
      (liftL (hashQuery M)) 1 1 := fun M =>
    wbound_liftL _ _ (WBound.query (spec := unifSpec + hashSpec L) wV wV (.inr M) le_rfl le_rfl)
  have := WBound.bind _ _ (wbound_of_queryBound (mgfBlocks L n) _ hQ) fun MS =>
    WBound.bind _ _ (hv MS) fun v => WBound.bind _ _ (hh MS.1) fun hM =>
      WBound.pure (wO (mgfBlocks L n)) (wO (mgfBlocks L n)) (MS.1, MS.2, v, hM) 0 0
  exact WBound.mono _ _ _ (by omega) (by omega) this

end Game1

theorem good1_init : Good1 (St.init : St L) := by
  refine ⟨fun X h => ?_, fun X Y v h _ => ?_⟩ <;> simp [St.init] at h

section Game1Bound

variable (n d : ℕ) (hL : 0 < L) (hn : ¬ Spec.ceilDiv (bits n - 1) 8 < L + L + 2)
include hL hn

theorem coll_good1 {G : ProbComp RsaKey} (adv : SignatureAlg.UnforgeableAdversary (scheme L G)) (e : ℕ) :
    ∀ z ∈ support (game (outerB hashLazy progLazy (signLazy n d)) adv ⟨n, e⟩),
      Coll z → ¬ Good1 z.2 := by
  intro z hz hc hg
  have hinv : ∀ {α : Type} (oa : OracleComp (ForgerOracles L) α) (s : St L), LogOK s →
      ∀ z ∈ support ((simulateQ (outerB hashLazy progLazy (signLazy n d)) oa).run s), LogOK z.2 :=
    fun oa => support_inv (outerB hashLazy progLazy (signLazy n d)) LogOK
      (fun t s h z hz => (g1_supp n d hL hn t s z hz).2 h) oa
  simp only [game, gameO, simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y1, hy1, y2, hy2, y3, hy3, rfl⟩ := hz
  have hl1 := hinv _ St.init (by simp [LogOK, St.init]) y1 hy1
  have hl2 := hinv _ y1.2 hl1 y2 hy2
  have hq : simulateQ (outerB hashLazy progLazy (signLazy (L := L) n d)) (liftL (hashQuery y1.1.1)) =
      hashLazy y1.1.1 := by
    simp [liftL, hashQuery, outerB, baseB]
  rw [hq] at hy3
  obtain ⟨h1, h2, h3, -⟩ := hashLazy_ext _ _ y3 hy3
  obtain ⟨q, hq, hne, heq⟩ := hc
  have hlog : LogOK y3.2 := fun q hq => h1 _ _ (hl2 q (h2 ▸ hq))
  exact hne (hg.2 _ _ _ (hlog q hq) (heq ▸ h3))

theorem prEvent_coll_game1 {G : ProbComp RsaKey} (adv : SignatureAlg.UnforgeableAdversary (scheme L G))
    (e qS qH : ℕ) (hQ : queryBound (adv.main ⟨n, e⟩) qS qH) :
    let B := mgfBlocks L n
    let A := qH + qS * (B + 2) + (B + 3)
    Pr{let z ← game (outerB hashLazy progLazy (signLazy n d)) adv ⟨n, e⟩}[Coll z] ≤
      (A.choose 2 : ℝ≥0∞) / 2 ^ (8 * L) := by
  intro B A
  refine (prEvent_mono_of_support _ _ _ (coll_good1 n d hL hn adv e)).trans ?_
  simpa only [St.init, List.length_nil, pairs, zero_mul, zero_add, game] using
    birthday_le (outerB hashLazy progLazy (signLazy n d)) (wO B) (g1_step n d hL hn)
      (fun t s z hz => (g1_supp n d hL hn t s z hz).1) _ (wbound_gameO n hL adv e qS qH hQ)
      St.init good1_init

end Game1Bound

end RsaPss.Proofs.Euf
