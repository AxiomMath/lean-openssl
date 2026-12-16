module

import all RsaPss.Proofs.Euf.Birthday

open OracleSpec OracleComp
open Spec.Modarith Spec.Notation
open scoped ENNReal

namespace RsaPss.Proofs.Euf

open Reduction

variable {L : ℕ}

def Dom (s : St L) : Prop := ∀ X, (s.cache X).isSome → X ∈ s.keys

def Inv3 (B : ℕ) (s : St L) : Prop :=
  Dom s ∧ ∀ X v, s.cache X = some v → isMPrime L X = true → ∀ c < B, (s.cache (blockPt v c)).isSome

theorem put_cext (s : St L) (X : List UInt8) (v : Vector UInt8 L) : CExt s (s.put X v) := by
  intro Y u hY
  unfold St.put
  cases hX : s.cache X with
  | some _ => exact hY
  | none =>
    have hYX : Y ≠ X := by rintro rfl; rw [hX] at hY; cases hY
    simp only
    rw [QueryCache.cacheQuery_of_ne _ _ hYX]; exact hY

theorem put_dom {s : St L} (hs : Dom s) (X : List UInt8) (v : Vector UInt8 L) : Dom (s.put X v) := by
  intro Y hY
  unfold St.put at hY ⊢
  cases hX : s.cache X with
  | some _ => rw [hX] at hY; exact hs Y hY
  | none =>
    rw [hX] at hY
    simp only at hY ⊢
    by_cases hYX : Y = X
    · simp [hYX]
    · rw [QueryCache.cacheQuery_of_ne _ _ hYX] at hY
      exact List.mem_append_left _ (hs Y hY)

theorem put_cached (s : St L) (X : List UInt8) (v : Vector UInt8 L) :
    ((s.put X v).cache X).isSome := by
  unfold St.put
  cases hX : s.cache X with
  | some _ => simp [hX]
  | none => simp

theorem put_keys {s : St L} {X Y : List UInt8} {v : Vector UInt8 L}
    (h : Y ∈ (s.put X v).keys) : Y ∈ s.keys ∨ Y = X := by
  unfold St.put at h
  split at h
  · exact Or.inl h
  · simpa using h

theorem put_bad (s : St L) (X : List UInt8) (v : Vector UInt8 L) : (s.put X v).bad = s.bad := by
  unfold St.put; split <;> rfl

theorem put_cache_cases (s : St L) (X : List UInt8) (v : Vector UInt8 L) (Y : List UInt8)
    (u : Vector UInt8 L) (h : (s.put X v).cache Y = some u) : s.cache Y = some u ∨ Y = X := by
  unfold St.put at h
  cases hX : s.cache X with
  | some _ => rw [hX] at h; exact Or.inl h
  | none =>
    rw [hX] at h
    by_cases hYX : Y = X
    · exact Or.inr hYX
    · simp only at h; rw [QueryCache.cacheQuery_of_ne _ _ hYX] at h; exact Or.inl h

section PutAll

variable (h : Vector UInt8 L)

theorem putAll_blocks_facts : ∀ (bs : List (Vector UInt8 L)) (c₀ : ℕ) (t : St L),
    CExt t (t.putAll (blockEntriesFrom h c₀ bs)) ∧
    (Dom t → Dom (t.putAll (blockEntriesFrom h c₀ bs))) ∧
    (∀ Y ∈ (t.putAll (blockEntriesFrom h c₀ bs)).keys, Y ∈ t.keys ∨ ∃ c, Y = blockPt h c) ∧
    (t.putAll (blockEntriesFrom h c₀ bs)).bad = t.bad ∧
    (∀ c < bs.length, ((t.putAll (blockEntriesFrom h c₀ bs)).cache (blockPt h (c₀ + c))).isSome) ∧
    (∀ Y u, (t.putAll (blockEntriesFrom h c₀ bs)).cache Y = some u →
      t.cache Y = some u ∨ ∃ c, Y = blockPt h c) := by
  intro bs
  induction bs with
  | nil =>
    intro c₀ t
    exact ⟨fun _ _ h => h, id, fun _ h => Or.inl h, rfl,
      fun _ hc => absurd hc (Nat.not_lt_zero _), fun _ _ h => Or.inl h⟩
  | cons b bs ih =>
    intro c₀ t
    have hput : t.putAll (blockEntriesFrom h c₀ (b :: bs)) =
        (t.put (blockPt h c₀) b).putAll (blockEntriesFrom h (c₀ + 1) bs) := rfl
    rw [hput]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (c₀ + 1) (t.put (blockPt h c₀) b)
    refine ⟨(put_cext _ _ _).trans h1, fun hd => h2 (put_dom hd _ _), ?_, ?_, ?_, ?_⟩
    · intro Y hY
      rcases h3 Y hY with hY | hY
      · rcases put_keys hY with hm | hm
        · exact Or.inl hm
        · exact Or.inr ⟨c₀, hm⟩
      · exact Or.inr hY
    · rw [h4, put_bad]
    · intro c hc
      cases c with
      | zero =>
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (put_cached t (blockPt h c₀) b)
        rw [Nat.add_zero, h1 _ _ hu]; rfl
      | succ c =>
        rw [show c₀ + (c + 1) = c₀ + 1 + c by omega]
        exact h5 c (by simp at hc; omega)
    · intro Y u hY
      rcases h6 Y u hY with hY | hY
      · rcases put_cache_cases t _ _ Y u hY with hY | hY
        · exact Or.inl hY
        · exact Or.inr ⟨c₀, hY⟩
      · exact Or.inr hY

end PutAll

theorem isMPrime_blockPt (h : Vector UInt8 L) (c : ℕ) : isMPrime L (blockPt h c) = false := by
  have h1 := length_i2osp_getD_le c
  simp only [isMPrime, blockPt, List.length_append, Vector.length_toList, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  left; omega

theorem isMPrime_mPrime (mH salt : Vector UInt8 L) : isMPrime L (mPrime mH salt) = true := by
  simp only [isMPrime, mPrime, List.length_append, List.length_replicate, Vector.length_toList,
    Bool.and_eq_true, beq_iff_eq]
  refine ⟨by omega, ?_⟩
  rw [List.append_assoc, List.take_left' (by simp)]

def toBlock (Y : List UInt8) : Option (Vector UInt8 L) :=
  if hY : Y.length = L then some ⟨Y.toArray, by simp [hY]⟩ else none

theorem toBlock_toList (h : Vector UInt8 L) : toBlock h.toList = some h := by
  obtain ⟨arr, harr⟩ := h
  simp [toBlock, harr]

def seedOf (X : List UInt8) : Option (Vector UInt8 L) :=
  if X.length = L + 4 then toBlock (X.take L) else none

def saltOf (X : List UInt8) : Option (Vector UInt8 L) :=
  if isMPrime L X then toBlock (X.drop (L + 8)) else none

def St.candidates (s : St L) (f : List UInt8 → Option (Vector UInt8 L)) : Finset (Vector UInt8 L) :=
  (s.keys.filterMap f).toFinset

def St.maxCandidates (s : St L) : ℕ :=
  max (s.candidates seedOf).card (s.candidates saltOf).card

@[simp] theorem maxCandidates_init : (St.init : St L).maxCandidates = 0 := by
  simp [St.maxCandidates, St.candidates, St.init]

theorem prEvent_candidate (s : St L) (f : List UInt8 → Option (Vector UInt8 L))
    (h : (s.candidates f).card ≤ s.maxCandidates) (P : Vector UInt8 L → Prop)
    (hp : ∀ v, P v → ∃ X ∈ s.keys, f X = some v) :
    Pr{let v ← ($ᵗ Vector UInt8 L : ProbComp _)}[P v] ≤
      (s.maxCandidates : ℝ≥0∞) / 2 ^ (8 * L) := by
  refine (prEvent_mono _ _ (fun v => v ∈ (s.candidates f).toList) fun v hv => ?_).trans ?_
  · rw [Finset.mem_toList, St.candidates, List.mem_toFinset]
    exact List.mem_filterMap.2 (hp v hv)
  refine (prEvent_uniform_mem _).trans ?_
  rw [Finset.length_toList]
  gcongr

private theorem candidates_grow {s t : St L} (f : List UInt8 → Option (Vector UInt8 L))
    (v : Option (Vector UInt8 L))
    (h : ∀ X ∈ t.keys, X ∈ s.keys ∨ f X = none ∨ f X = v) :
    (t.candidates f).card ≤ (s.candidates f).card + 1 := by
  refine (Finset.card_le_card (t := insert (v.getD (Vector.replicate L 0)) (s.candidates f))
    ?_).trans (Finset.card_insert_le _ _)
  intro w hw
  simp only [St.candidates, List.mem_toFinset, List.mem_filterMap, Finset.mem_insert] at hw ⊢
  obtain ⟨X, hX, he⟩ := hw
  rcases h X hX with hold | hnone | hv
  · exact Or.inr ⟨X, hold, he⟩
  · rw [hnone] at he; cases he
  · rw [← hv, he]; exact Or.inl rfl

theorem candidates_put (s : St L) (X : List UInt8) (v : Vector UInt8 L) :
    (s.put X v).maxCandidates ≤ s.maxCandidates + 1 := by
  have h := fun f => candidates_grow (s := s) (t := s.put X v) f (f X) fun Y hY =>
    (put_keys hY).imp_right fun he => Or.inr (congrArg f he)
  exact max_le ((h seedOf).trans (Nat.add_le_add_right (le_max_left _ _) 1))
    ((h saltOf).trans (Nat.add_le_add_right (le_max_right _ _) 1))

theorem candidates_prog {s t : St L} {X : List UInt8} (hM : isMPrime L X = true)
    (v : Vector UInt8 L)
    (hk : ∀ Y ∈ t.keys, Y ∈ (s.put X v).keys ∨ ∃ c, Y = blockPt v c) :
    t.maxCandidates ≤ s.maxCandidates + 1 := by
  refine max_le ((candidates_grow seedOf (some v) ?_).trans
    (Nat.add_le_add_right (le_max_left _ _) 1)) ((candidates_grow saltOf (saltOf X) ?_).trans
    (Nat.add_le_add_right (le_max_right _ _) 1))
  · intro Y hY
    rcases hk Y hY with hy | ⟨c, rfl⟩
    · rcases put_keys hy with hy | rfl
      · exact Or.inl hy
      · simp only [isMPrime, Bool.and_eq_true, beq_iff_eq] at hM
        exact Or.inr (Or.inl (ite_eq_right (by omega)))
    · right
      unfold seedOf
      split
      · right
        rw [blockPt, List.take_left' (by simp), toBlock_toList]
      · exact Or.inl rfl
  · intro Y hY
    rcases hk Y hY with hy | ⟨c, rfl⟩
    · exact (put_keys hy).imp_right fun he => Or.inr (congrArg saltOf he)
    · simp [saltOf, isMPrime_blockPt]

section Handlers

variable (B : ℕ)

theorem inv3_prog {s : St L} (hI : Inv3 B s) {X : List UInt8} (hX : s.cache X = none)
    (h : Vector UInt8 L) {bs : List (Vector UInt8 L)} (hbs : bs.length = B) :
    Inv3 B ((s.put X h).putAll (blockEntries h bs)) := by
  show Inv3 B ((s.put X h).putAll (blockEntriesFrom h 0 bs))
  obtain ⟨h1, h2, -, -, h5, h6⟩ := putAll_blocks_facts h bs 0 (s.put X h)
  refine ⟨h2 (put_dom hI.1 X h), fun Y u hY hYM c hc => ?_⟩
  rcases h6 Y u hY with hY' | ⟨c', rfl⟩
  · rcases put_cache_cases s X h Y u hY' with hY' | hYX
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hI.2 Y u hY' hYM c hc)
      rw [(put_cext s X h).trans h1 _ _ hw]; rfl
    · rw [hYX] at hY
      have hXh : (s.put X h).cache X = some h := by
        rw [put_cache_of_none hX, QueryCache.cacheQuery_self]
      have := h1 _ _ hXh
      rw [this] at hY; cases hY
      have := h5 c (by omega)
      rwa [Nat.zero_add] at this
  · rw [isMPrime_blockPt] at hYM; cases hYM

theorem inv3_plain {s : St L} (hI : Inv3 B s) {X : List UInt8} (hM : isMPrime L X = false)
    (v : Vector UInt8 L) : Inv3 B (s.put X v) := by
  refine ⟨put_dom hI.1 X v, fun Y u hY hYM c hc => ?_⟩
  rcases put_cache_cases s X v Y u hY with hY' | rfl
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hI.2 Y u hY' hYM c hc)
    rw [put_cext s X v _ _ hw]; rfl
  · rw [hM] at hYM; cases hYM

theorem prog_facts {s : St L} (hI : Inv3 B s) {X : List UInt8} (hX : s.cache X = none)
    (hM : isMPrime L X = true)
    (h : Vector UInt8 L) {bs : List (Vector UInt8 L)} (hbs : bs.length = B) :
    let t := (s.put X h).putAll (blockEntries h bs)
    Inv3 B t ∧ CExt s t ∧ t.log = s.log ∧ t.cache X = some h ∧
      t.maxCandidates ≤ s.maxCandidates + 1 ∧ t.bad = s.bad := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := putAll_blocks_facts h bs 0 (s.put X h)
  refine ⟨inv3_prog B hI hX h hbs, (put_cext s X h).trans h1, ?_, ?_, ?_, ?_⟩
  · simp only [blockEntries, putAll_log, put_log]
  · exact h1 _ _ (by rw [put_cache_of_none hX, QueryCache.cacheQuery_self])
  · exact candidates_prog hM h h3
  · simp only [blockEntries] at h4 ⊢; rw [h4, put_bad]

theorem hashEager_supp (X : List UInt8) (s : St L) (hI : Inv3 B s) :
    ∀ z ∈ support ((hashEager B X).run s), Inv3 B z.2 ∧ CExt s z.2 ∧ z.2.log = s.log ∧
      z.2.cache X = some z.1 ∧
      z.2.maxCandidates ≤ s.maxCandidates + 1 ∧
      (z.2.bad = true → s.bad = true ∨ (isMPrime L X = true ∧ s.cache X = none ∧ s.seedHit z.1)) := by
  intro z hz
  cases hX : s.cache X with
  | some v =>
    rw [hashEager_run_some B hX] at hz
    simp at hz; subst hz
    exact ⟨hI, fun _ _ h => h, rfl, hX, by dsimp only; omega, fun h => Or.inl h⟩
  | none =>
    cases hM : isMPrime L X
    · rw [hashEager_run_plain B hX hM] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨v, -, rfl⟩ := hz
      refine ⟨inv3_plain B hI hM v, put_cext s X v, put_log _ _ _, ?_, ?_, fun h => ?_⟩
      · rw [put_cache_of_none hX, QueryCache.cacheQuery_self]
      · exact candidates_put s X v
      · rw [put_bad] at h; exact Or.inl h
    · rw [hashEager_run_prog B hX hM] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨h, -, bs, hbs, rfl⟩ := hz
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ :=
        prog_facts B hI hX hM h (length_of_mem_support_sampleBlocks hbs)
      refine ⟨f1, f2, f3, f4, f5, fun hb => ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact Or.inl hb
      · exact Or.inr ⟨rfl, rfl, hb⟩

theorem progEager_supp (X : List UInt8) (s : St L) (hI : Inv3 B s) (hM : isMPrime L X = true) :
    ∀ z ∈ support ((progEager B X).run s), Inv3 B z.2 ∧ CExt s z.2 ∧ z.2.log = s.log ∧
      z.2.cache X = some z.1 ∧ z.2.maxCandidates ≤ s.maxCandidates + 1 ∧ z.2.bad = s.bad := by
  intro z hz
  cases hX : s.cache X with
  | some v =>
    rw [progEager_run_some B hX] at hz
    simp at hz; subst hz
    exact ⟨hI, fun _ _ h => h, rfl, hX, by dsimp only; omega, rfl⟩
  | none =>
    rw [progEager_run_none B hX] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨h, -, bs, hbs, rfl⟩ := hz
    exact prog_facts B hI hX hM h (length_of_mem_support_sampleBlocks hbs)

theorem prEvent_seedHit (s : St L) (hD : Dom s) :
    Pr{let h ← ($ᵗ Vector UInt8 L : ProbComp _)}[s.seedHit h] ≤
      (s.maxCandidates : ℝ≥0∞) / 2 ^ (8 * L) := by
  refine prEvent_candidate s seedOf (le_max_left _ _) _ ?_
  rintro h ⟨X, hX, hlen, he⟩
  exact ⟨X, hD X hX, by simp [seedOf, hlen, he, toBlock_toList]⟩

theorem hashEager_bad (X : List UInt8) (s : St L) (hI : Inv3 B s) (hb : s.bad = false) :
    Pr{let z ← (hashEager B X).run s}[z.2.bad = true ∨ ¬ Inv3 B z.2] ≤
      (if isMPrime L X then 1 else 0) * ((s.maxCandidates : ℝ≥0∞) / 2 ^ (8 * L)) := by
  refine (prEvent_mono_of_support _ _ (fun z => isMPrime L X = true ∧ s.cache X = none ∧
    s.seedHit z.1) fun z hz h => ?_).trans ?_
  · obtain ⟨f1, -, -, -, -, f6⟩ := hashEager_supp B X s hI z hz
    rcases h with h | h
    · rcases f6 h with h | h
      · rw [hb] at h; cases h
      · exact h
    · exact (h f1).elim
  cases hM : isMPrime L X
  · simp
  cases hX : s.cache X with
  | some v => simp
  | none =>
    rw [hashEager_run_prog B hX hM]
    simp only [ite_true, one_mul, true_and]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun h => s.seedHit h) _
      (ε := 0) fun h _ hh => ?_).trans ?_
    · rw [prEvent_eq_zero_of_forall_mem_support]
      intro z hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨bs, -, rfl⟩ := hz
      exact hh
    · rw [add_zero]; exact prEvent_seedHit s hI.1

end Handlers

section Sign

variable (B : ℕ)

noncomputable def cw (s : St L) (X : List UInt8) : ℕ := if (s.cache X).isSome then 0 else 1

theorem cached_sim (s : St L) {α : Type} (oa : OracleComp (hashSpec L) α)
    (h : WBound (cw s) (cw s) oa 0 0) :
    ∀ z ∈ support ((simulateQ (hashEager B) oa).run s), z.2 = s := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro z hz; simp at hz; subst hz; rfl
  | query_bind t k ih =>
    intro z hz
    rw [WBound, isQueryBound_query_bind_iff] at h
    obtain ⟨⟨hw, -⟩, hk⟩ := h
    have hc : (s.cache t).isSome := by
      by_contra hn; simp [cw, hn] at hw
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hc
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, hashEager_run_some B hv, pure_bind] at hz
    exact ih v (by simpa only [Nat.zero_sub] using hk v) z hz

theorem pss_cached (n d : ℕ) (salt : Vector UInt8 L) (M : List UInt8) (hL : 0 < L)
    (hn : ¬ Spec.ceilDiv (bits n - 1) 8 < L + L + 2) (s : St L) (hI : Inv3 (mgfBlocks L n) s)
    {mH h : Vector UInt8 L} (hM : s.cache M = some mH) (hM' : s.cache (mPrime mH salt) = some h) :
    ∀ z ∈ support ((simulateQ (hashEager (mgfBlocks L n)) (pssSignWith hq ⟨n, d⟩ salt.toList M)).run s),
      z.2 = s := by
  obtain ⟨K, hK, hKb⟩ := sign_split n d salt M hL hn
  rw [hK]
  intro z hz
  simp only [simulateQ_bind, hq, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind, hashEager_run_some _ hM, pure_bind,
    hashEager_run_some _ hM'] at hz
  have hb := hKb (cw s) (cw s) 0 0 mH h fun c hc => by
    have := hI.2 _ _ hM' (isMPrime_mPrime mH salt) c hc
    simp [cw, this]
  simp only [Nat.mul_zero] at hb
  exact cached_sim _ s _ hb z hz

end Sign

section SignStep

variable (n d : ℕ) (hL : 0 < L) (hn : ¬ Spec.ceilDiv (bits n - 1) 8 < L + L + 2)
include hL hn

theorem signEager_rest (M : List UInt8) (salt : Vector UInt8 L) (y : Vector UInt8 L × St L)
    (hI : Inv3 (mgfBlocks L n) y.2) (hM : y.2.cache M = some y.1) :
    ∀ z ∈ support ((progEager (mgfBlocks L n) (mPrime y.1 salt)).run y.2 >>= fun p =>
        (simulateQ (hashEager (mgfBlocks L n)) (pssSignWith hq ⟨n, d⟩ salt.toList M)).run p.2 >>=
          fun q => (logB (M, y.1)).run q.2 >>= fun r => (pure (q.1, r.2) : ProbComp _)),
      Inv3 (mgfBlocks L n) z.2 ∧ z.2.bad = y.2.bad ∧
        z.2.maxCandidates ≤ y.2.maxCandidates + 1 := by
  intro z hz
  simp only [mem_support_bind_iff, logB_run, support_pure, Set.mem_singleton_iff, pure_bind] at hz
  obtain ⟨p, hp, q, hq, rfl⟩ := hz
  obtain ⟨f1, f2, -, f4, f5, f6⟩ := progEager_supp _ _ _ hI (isMPrime_mPrime _ _) p hp
  have := pss_cached n d salt M hL hn p.2 f1 (f2 _ _ hM) f4 q hq
  rw [this]
  exact ⟨f1, f6, f5⟩

theorem signEager_run (M : List UInt8) (s : St L) :
    (simulateQ (baseB (hashEager (mgfBlocks L n)) (progEager (mgfBlocks L n))) (signEager n d M)).run s =
      ($ᵗ Vector UInt8 L : ProbComp _) >>= fun salt =>
        (hashEager (mgfBlocks L n) M).run s >>= fun y =>
          (progEager (mgfBlocks L n) (mPrime y.1 salt)).run y.2 >>= fun p =>
            (simulateQ (hashEager (mgfBlocks L n)) (pssSignWith hq ⟨n, d⟩ salt.toList M)).run p.2 >>=
              fun q => (logB (M, y.1)).run q.2 >>= fun r => (pure (q.1, r.2) : ProbComp _) := by
  simp only [signEager, simulateQ_bind, simulateQ_hashE, simulateQ_progE, simulateQ_logE,
    simulateQ_pure, simulateQ_baseB_pssSign, StateT.run_bind, run_simulateQ_unifE,
    StateT.run_pure, bind_map_left]

theorem signEager_supp (M : List UInt8) (s : St L) (hI : Inv3 (mgfBlocks L n) s) :
    ∀ z ∈ support ((simulateQ (baseB (hashEager (mgfBlocks L n)) (progEager (mgfBlocks L n)))
      (signEager n d M)).run s), Inv3 (mgfBlocks L n) z.2 ∧
        z.2.maxCandidates ≤ s.maxCandidates + 2 := by
  intro z hz
  rw [signEager_run n d hL hn] at hz
  simp only [mem_support_bind_iff] at hz
  obtain ⟨salt, -, y, hy, hz⟩ := hz
  obtain ⟨g1, -, -, g4, g5, -⟩ := hashEager_supp _ M s hI y hy
  obtain ⟨r1, -, r3⟩ := signEager_rest n d hL hn M salt y g1 g4 z
    (by simp only [mem_support_bind_iff]; exact hz)
  refine ⟨r1, ?_⟩
  omega

theorem signEager_bad (M : List UInt8) (s : St L) (hI : Inv3 (mgfBlocks L n) s)
    (hb : s.bad = false) :
    Pr{let z ← (simulateQ (baseB (hashEager (mgfBlocks L n)) (progEager (mgfBlocks L n)))
      (signEager n d M)).run s}[z.2.bad = true ∨ ¬ Inv3 (mgfBlocks L n) z.2] ≤
      (s.maxCandidates : ℝ≥0∞) / 2 ^ (8 * L) := by
  rw [signEager_run n d hL hn]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun _ => False) _
    (ε := (s.maxCandidates : ℝ≥0∞) / 2 ^ (8 * L)) fun salt _ _ => ?_).trans (by simp)
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun y => y.2.bad = true ∨ ¬ Inv3 (mgfBlocks L n) y.2) _ (ε := 0) fun y hy hy' => ?_).trans ?_
  · push_neg at hy'
    obtain ⟨g1, -, -, g4, -, -⟩ := hashEager_supp _ M s hI y hy
    rw [prEvent_eq_zero_of_forall_mem_support]
    intro z hz
    obtain ⟨r1, r2, -⟩ := signEager_rest n d hL hn M salt y g1 g4 z hz
    rw [r2]
    simp only [hy'.1, Bool.false_eq_true, false_or, not_not]
    exact r1
  · rw [add_zero]
    refine (hashEager_bad _ M s hI hb).trans ?_
    split <;> simp

end SignStep

theorem wbound_of_queryBound_gen (w g : (ForgerOracles L).Domain → ℕ) (wh gh ws gs : ℕ)
    (hu : ∀ k, w (.inl (.inl k)) = 0 ∧ g (.inl (.inl k)) = 0)
    (hh : ∀ X, w (.inl (.inr X)) ≤ wh ∧ g (.inl (.inr X)) ≤ gh)
    (hs : ∀ M, w (.inr M) ≤ ws ∧ g (.inr M) ≤ gs) {α : Type} (oa : OracleComp (ForgerOracles L) α) :
    ∀ {qS qH : ℕ}, queryBound oa qS qH →
      WBound w g oa (qH * wh + qS * ws) (qH * gh + qS * gs) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intros; trivial
  | query_bind t k ih =>
    intro qS qH hQ
    obtain ⟨h1, h2⟩ := hQ
    rw [isQueryBoundP_query_bind_iff] at h1 h2
    rw [WBound, isQueryBound_query_bind_iff]
    rcases t with (k' | X) | M'
    · simp only [Sum.isRight_inl, Sum.elim_inl, Bool.false_eq_true, ite_false] at h1 h2
      rw [(hu k').1, (hu k').2]
      exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, fun u => ih u ⟨h1.2 u, h2.2 u⟩⟩
    · simp only [Sum.isRight_inl, Sum.elim_inl, Sum.isRight_inr, Bool.false_eq_true,
        ite_false, ite_true, not_true, false_or] at h1 h2
      obtain ⟨q, rfl⟩ : ∃ q, qH = q + 1 := ⟨qH - 1, by omega⟩
      have e1 := (hh X).1
      have e2 := (hh X).2
      refine ⟨⟨by simp only [Nat.succ_mul]; omega, by simp only [Nat.succ_mul]; omega⟩, fun u => ?_⟩
      have := ih u ⟨h1.2 u, by simpa using h2.2 u⟩
      exact WBound.mono _ _ _ (by simp only [Nat.succ_mul]; omega) (by simp only [Nat.succ_mul]; omega) this
    · simp only [Sum.isRight_inr, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true,
        not_true, false_or] at h1 h2
      obtain ⟨q, rfl⟩ : ∃ q, qS = q + 1 := ⟨qS - 1, by omega⟩
      have e1 := (hs M').1
      have e2 := (hs M').2
      refine ⟨⟨by simp only [Nat.succ_mul]; omega, by simp only [Nat.succ_mul]; omega⟩, fun u => ?_⟩
      have := ih u ⟨by simpa using h1.2 u, h2.2 u⟩
      exact WBound.mono _ _ _ (by simp only [Nat.succ_mul]; omega) (by simp only [Nat.succ_mul]; omega) this

theorem simulateQ_outerB_liftL_hash (H : QueryImpl (hashSpec L) (StateT (St L) ProbComp))
    (P : QueryImpl (progSpec L) (StateT (St L) ProbComp))
    (sign : List UInt8 → OracleComp (ExtSpec L) (List UInt8)) {α : Type}
    (oa : OracleComp (hashSpec L) α) :
    simulateQ (outerB H P sign) (liftL (simulateQ (fun X => hashQuery X) oa)) = simulateQ H oa := by
  unfold liftL
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  ext X
  simp [hashQuery, outerB, baseB]

theorem not_isMPrime_of_length {X : List UInt8} (h : X.length ≤ L + 4) : isMPrime L X = false := by
  simp only [isMPrime, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

section Tail

variable (n : ℕ) (hL : 0 < L)
include hL

def flag3 (B : ℕ) (s : St L) : Prop := s.bad = true ∨ ¬ Inv3 B s

theorem tail_bad (e : ℕ) (M S : List UInt8) (T : ℕ) (s : St L) (hs : ¬ flag3 (mgfBlocks L n) s)
    (hT : s.maxCandidates + (mgfBlocks L n + 2) ≤ T) :
    Pr{let z ← (simulateQ (hashEager (mgfBlocks L n)) (pssVerifyWith hq n e M S L >>= fun v =>
        hq M >>= fun hM => pure (v, hM))).run s}[flag3 (mgfBlocks L n) z.2] ≤
      2 * ((T : ℝ≥0∞) / 2 ^ (8 * L)) := by
  set B := mgfBlocks L n
  simp only [flag3, not_or, not_not] at hs
  obtain ⟨hb, hI⟩ := hs
  have hb' : s.bad = false := by simpa using hb
  have hδ : ∀ s' : St L, s'.maxCandidates ≤ T →
      (s'.maxCandidates : ℝ≥0∞) / 2 ^ (8 * L) ≤ (T : ℝ≥0∞) / 2 ^ (8 * L) := fun s' h => by
    gcongr
  have hstep1 : ∀ s' : St L, Inv3 B s' → s'.bad = false → s'.maxCandidates ≤ T →
      Pr{let z ← (hashEager B M).run s'}[flag3 B z.2] ≤ (T : ℝ≥0∞) / 2 ^ (8 * L) := by
    intro s' hI' hb'' hT'
    refine (hashEager_bad B M s' hI' hb'').trans ?_
    refine le_trans ?_ (hδ s' hT')
    by_cases hM : isMPrime L M <;> simp [hM]
  have hsq : ∀ X : List UInt8, simulateQ (hashEager (L := L) B) (hq X) = hashEager B X := by
    intro X; simp [hq]
  obtain ⟨E, R, hE, hR⟩ := verify_split n e M S hL
  rw [hE]
  cases E
  ·
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_assoc, simulateQ_bind, StateT.run_bind, hsq]
    rw [show (2 : ℝ≥0∞) * ((T : ℝ≥0∞) / 2 ^ (8 * L)) =
      (T : ℝ≥0∞) / 2 ^ (8 * L) + 1 * ((T : ℝ≥0∞) / 2 ^ (8 * L)) by ring]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun y => flag3 B y.2) _
      fun y hy hy' => ?_).trans (add_le_add (hstep1 s hI hb' (by omega)) le_rfl)
    simp only [flag3, not_or, not_not] at hy'
    obtain ⟨g1, -, -, g4, g5, -⟩ := hashEager_supp B M s hI y hy
    let w' : List UInt8 → ℕ := fun X => if isMPrime L X = true ∧ X ≠ M then 1 else 0
    let g' : List UInt8 → ℕ := fun X => if X = M then 0 else 1
    have hW : WBound w' g' (R y.1 >>= fun v => hq M >>= fun hM =>
        (pure (v, hM) : OracleComp (hashSpec L) _)) 1 (B + 1) := by
      have hshort : ∀ X : List UInt8, X.length ≤ L + 4 → w' X ≤ 0 ∧ g' X ≤ 1 := by
        intro X hX
        have := not_isMPrime_of_length hX
        simp only [w', g', this]
        refine ⟨by simp, by split <;> simp⟩
      have hall : ∀ X : List UInt8, w' X ≤ 1 ∧ g' X ≤ 1 := by
        intro X
        simp only [w', g']
        refine ⟨by split <;> simp, by split <;> simp⟩
      have := WBound.bind w' g' (hR w' g' 0 1 1 1 hshort hall y.1) fun v =>
        WBound.bind w' g' (WBound.query (spec := hashSpec L) w' g' M (M := 0) (G := 0)
          (by simp [w']) (by simp [g'])) fun hM => WBound.pure w' g' (v, hM) 0 0
      exact WBound.mono _ _ _ (by simp) (by simp; omega) this
    have hflag := prEvent_flag_le (hashEager B) (fun s' => flag3 B s' ∨ s'.cache M = none)
      St.maxCandidates w' g' T ((T : ℝ≥0∞) / 2 ^ (8 * L))
      (fun X s' hs' hS' => ?_) (fun X s' hs' z hz => ?_) _ 1 (B + 1) hW y.2
      (by simp only [flag3, not_or, not_not]; exact ⟨⟨hy'.1, hy'.2⟩, by rw [g4]; simp⟩)
      (by omega)
    · refine (prEvent_mono _ (fun z : (Bool × Vector UInt8 L) × St L => flag3 B z.2)
        (fun z : (Bool × Vector UInt8 L) × St L => flag3 B z.2 ∨ z.2.cache M = none)
        fun z hz => Or.inl hz).trans
        (hflag.trans (by simp))
    ·
      simp only [flag3, not_or, not_not] at hs'
      obtain ⟨⟨hb1, hI1⟩, hM1⟩ := hs'
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hM1
      by_cases hXM : X = M
      · subst hXM
        rw [hashEager_run_some B hv, prEvent_eq_zero_of_forall_mem_support]
        · exact zero_le
        · intro z hz
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          simp only [flag3, not_or, not_not, hv]
          exact ⟨⟨hb1, hI1⟩, by simp⟩
      · refine (prEvent_mono_of_support _ _ (fun z => flag3 B z.2) fun z hz h => ?_).trans ?_
        · obtain ⟨-, f2, -⟩ := hashEager_supp B X s' hI1 z hz
          rcases h with h | h
          · exact h
          · rw [f2 _ _ hv] at h; cases h
        · refine (hashEager_bad B X s' hI1 (by simpa using hb1)).trans ?_
          simp only [w', hXM, ne_eq, not_false_eq_true, and_true]
          gcongr
          · split <;> simp
          · omega
    ·
      simp only [flag3, not_or, not_not] at hs'
      obtain ⟨⟨-, hI1⟩, hM1⟩ := hs'
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hM1
      by_cases hXM : X = M
      · subst hXM
        rw [hashEager_run_some B hv] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp [g']
      · obtain ⟨-, -, -, -, f5, -⟩ := hashEager_supp B X s' hI1 z hz
        simpa [g', hXM] using f5
  · simp only [ite_true, pure_bind]
    rw [simulateQ_bind, StateT.run_bind, hsq]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun y => flag3 B y.2) _ (ε := 0)
      fun y _ hy' => ?_).trans ?_
    · rw [prEvent_eq_zero_of_forall_mem_support]
      intro z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hy'
    · rw [add_zero]
      refine (hstep1 s hI hb' (by omega)).trans ?_
      calc (T : ℝ≥0∞) / 2 ^ (8 * L) = 1 * ((T : ℝ≥0∞) / 2 ^ (8 * L)) := (one_mul _).symm
        _ ≤ 2 * ((T : ℝ≥0∞) / 2 ^ (8 * L)) := by gcongr; norm_num

end Tail

def wO3 : (ForgerOracles L).Domain → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr X) => if isMPrime L X then 1 else 0
  | .inr _ => 1

def gO3 : (ForgerOracles L).Domain → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

theorem inv3_init (B : ℕ) : Inv3 B (St.init : St L) := by
  refine ⟨fun X h => ?_, fun X v h => ?_⟩ <;> simp [St.init] at h

section Game3

variable (n d : ℕ) (hL : 0 < L) (hn : ¬ Spec.ceilDiv (bits n - 1) 8 < L + L + 2)
include hL hn

theorem g3_supp (t : (ForgerOracles L).Domain) (s : St L) (hI : Inv3 (mgfBlocks L n) s) :
    ∀ z ∈ support ((outerB (hashEager (mgfBlocks L n)) (progEager (mgfBlocks L n))
      (signEager n d) t).run s), Inv3 (mgfBlocks L n) z.2 ∧
        z.2.maxCandidates ≤ s.maxCandidates + gO3 t := by
  intro z hz
  rcases t with (k | X) | M
  · change z ∈ support ((unifB k).run s) at hz
    rw [unifB_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨hI, by simp [gO3]⟩
  · change z ∈ support ((hashEager (mgfBlocks L n) X).run s) at hz
    obtain ⟨h1, -, -, -, h5, -⟩ := hashEager_supp _ X s hI z hz
    exact ⟨h1, by simpa [gO3] using h5⟩
  · change z ∈ support ((simulateQ (baseB (hashEager (mgfBlocks L n)) (progEager (mgfBlocks L n)))
      (signEager n d M)).run s) at hz
    obtain ⟨h1, h2⟩ := signEager_supp n d hL hn M s hI z hz
    exact ⟨h1, by simpa [gO3] using h2⟩

theorem g3_step (S : ℕ) (t : (ForgerOracles L).Domain) (s : St L) (hs : ¬ flag3 (mgfBlocks L n) s)
    (hS : s.maxCandidates + gO3 t ≤ S) :
    Pr{let z ← (outerB (hashEager (mgfBlocks L n)) (progEager (mgfBlocks L n))
      (signEager n d) t).run s}[flag3 (mgfBlocks L n) z.2] ≤
      wO3 t * ((S : ℝ≥0∞) / 2 ^ (8 * L)) := by
  simp only [flag3, not_or, not_not] at hs
  obtain ⟨hb, hI⟩ := hs
  have hb' : s.bad = false := by simpa using hb
  have hS' : (s.maxCandidates : ℝ≥0∞) / 2 ^ (8 * L) ≤ (S : ℝ≥0∞) / 2 ^ (8 * L) := by
    gcongr; omega
  rcases t with (k | X) | M
  · rw [prEvent_eq_zero_of_forall_mem_support]
    · exact zero_le
    · intro z hz
      obtain ⟨h1, -⟩ := g3_supp n d hL hn _ s hI z hz
      change z ∈ support ((unifB k).run s) at hz
      rw [unifB_run] at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨u, -, rfl⟩ := hz
      simp only [flag3, not_or, not_not]; exact ⟨hb, hI⟩
  · change Pr{let z ← (hashEager (mgfBlocks L n) X).run s}[flag3 (mgfBlocks L n) z.2] ≤ _
    refine (hashEager_bad _ X s hI hb').trans ?_
    simp only [wO3]
    gcongr
    split <;> simp
  · change Pr{let z ← (simulateQ (baseB (hashEager (mgfBlocks L n)) (progEager (mgfBlocks L n)))
      (signEager n d M)).run s}[flag3 (mgfBlocks L n) z.2] ≤ _
    refine (signEager_bad n d hL hn M s hI hb').trans ?_
    simp only [wO3, Nat.cast_one, one_mul]
    exact hS'

omit hL hn in
theorem wbound_adv3 {G : ProbComp RsaKey} (adv : SignatureAlg.UnforgeableAdversary (scheme L G))
    (e qS qH : ℕ) (hQ : queryBound (adv.main ⟨n, e⟩) qS qH) :
    WBound (wO3 (L := L)) gO3 (adv.main ⟨n, e⟩) (qH * 1 + qS * 1)
      (qH * 1 + qS * 2) :=
  wbound_of_queryBound_gen _ _ _ _ _ _ (fun _ => ⟨rfl, rfl⟩)
    (fun X => ⟨by simp only [wO3]; split <;> simp, le_rfl⟩)
    (fun _ => ⟨le_rfl, le_rfl⟩) _ hQ

omit hL hn in
theorem tail_eq {G : ProbComp RsaKey} (H : QueryImpl (hashSpec L) (StateT (St L) ProbComp))
    (P : QueryImpl (progSpec L) (StateT (St L) ProbComp))
    (sign : List UInt8 → OracleComp (ExtSpec L) (List UInt8)) (e : ℕ)
    (MS : List UInt8 × List UInt8) :
    simulateQ (outerB H P sign) (do
        let v ← liftL ((scheme L G).verify ⟨n, e⟩ MS.1 MS.2)
        let hM ← liftL (hashQuery MS.1)
        pure (MS.1, MS.2, v, hM)) =
      (fun p => (MS.1, MS.2, p.1, p.2)) <$> simulateQ H (pssVerifyWith hq n e MS.1 MS.2 L >>=
        fun v => hq MS.1 >>= fun hM => pure (v, hM)) := by
  rw [← simulateQ_outerB_liftL_hash H P sign]
  have hv : (scheme L G).verify ⟨n, e⟩ MS.1 MS.2 =
      simulateQ (fun X => hashQuery X) (pssVerifyWith hq n e MS.1 MS.2 L) :=
    pssVerifyWith_eq_simulateQ (m := OracleComp (unifSpec + hashSpec L)) (fun X => hashQuery X) _ _ _ _ _
  have hh : hashQuery (L := L) MS.1 = simulateQ (fun X => hashQuery X) (hq MS.1) := by simp [hq]
  rw [hv, hh]
  simp [liftL, simulateQ_bind, map_bind]

end Game3

section Game3Bound

variable (n d : ℕ) (hL : 0 < L) (hn : ¬ Spec.ceilDiv (bits n - 1) 8 < L + L + 2)
include hL hn

theorem prEvent_bad_game3 {G : ProbComp RsaKey} (adv : SignatureAlg.UnforgeableAdversary (scheme L G))
    (e qS qH : ℕ) (hQ : queryBound (adv.main ⟨n, e⟩) qS qH) (T : ℕ)
    (hT : qH + 2 * qS + mgfBlocks L n + 2 ≤ T) :
    Pr{let z ← game (outerB (hashEager (mgfBlocks L n)) (progEager (mgfBlocks L n))
      (signEager n d)) adv ⟨n, e⟩}[z.2.bad = true] ≤
      (((qH + qS + 2) * T : ℕ) : ℝ≥0∞) / 2 ^ (8 * L) := by
  set O := outerB (hashEager (L := L) (mgfBlocks L n)) (progEager (mgfBlocks L n)) (signEager n d)
  set δ : ℝ≥0∞ := (T : ℝ≥0∞) / 2 ^ (8 * L)
  have hwb := wbound_adv3 n adv e qS qH hQ
  refine (prEvent_mono _ _ (fun z : Out L × St L => flag3 (mgfBlocks L n) z.2) fun z h => Or.inl h).trans ?_
  unfold game gameO
  rw [simulateQ_bind, StateT.run_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => flag3 (mgfBlocks L n) z.2) _ (ε := 2 * δ)
    fun z hz hz' => ?_).trans ?_
  · rw [tail_eq n _ _ _ e z.1, StateT.run_map, prEvent_map]
    obtain ⟨hsz, -⟩ := size_le_of_wbound_inv wO3 gO3 O St.maxCandidates (Inv3 (mgfBlocks L n))
      (fun t s hI z hz => (g3_supp n d hL hn t s hI z hz).1)
      (fun t s hI z hz => (g3_supp n d hL hn t s hI z hz).2) _ hwb St.init (inv3_init (mgfBlocks L n)) z hz
    exact tail_bad n hL e z.1.1 z.1.2 T z.2 hz' (by simp at hsz; omega)
  · have hadv := prEvent_flag_le O (flag3 (mgfBlocks L n)) St.maxCandidates wO3 gO3 T δ
      (fun t s hs hS => g3_step n d hL hn T t s hs hS)
      (fun t s hs z hz => (g3_supp n d hL hn t s (by
        simp only [flag3, not_or] at hs
        exact not_not.1 hs.2) z hz).2)
      (adv.main ⟨n, e⟩) _ _ hwb St.init
      (by simp only [flag3, not_or, not_not]; exact ⟨by simp [St.init], inv3_init (mgfBlocks L n)⟩)
      (by simp; omega)
    refine (add_le_add hadv le_rfl).trans (le_of_eq ?_)
    simp only [δ, Nat.cast_mul, mul_div_assoc, Nat.mul_one]
    push_cast
    ring

end Game3Bound

theorem hn_of_bits {n : ℕ} (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) :
    ¬ Spec.ceilDiv (bits n - 1) 8 < L + L + 2 := by
  intro h
  have := (Spec.ceilDiv_le_iff (a := bits n - 1) (b := 8) (n := L + L + 1) (by norm_num)).1
    (by omega)
  omega

end RsaPss.Proofs.Euf
