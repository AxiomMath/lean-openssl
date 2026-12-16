module

import all RsaPss.Proofs.Euf.Swap
import all RsaPss.Proofs.Euf.Coupling
import Mathlib.Data.List.GetD

open OracleSpec OracleComp

namespace RsaPss.Proofs.Euf

open Reduction

variable {L : ℕ}

def SwapInvP (ls : St L) (pts : List (List UInt8)) (es : List (Vector UInt8 L) → St L) : Prop :=
  ∀ vs : List (Vector UInt8 L), vs.length = pts.length →
    (∀ X, (es vs).cache X = ovl ls.cache pts vs X) ∧ (es vs).log = ls.log

def SwapInv (ls : St L) (m : ℕ) (es : List (Vector UInt8 L) → St L) : Prop :=
  ∃ pts : List (List UInt8), pts.length = m ∧ SwapInvP ls pts es

theorem put_cache_of_none {s : St L} {X : List UInt8} (h : s.cache X = none) (v : Vector UInt8 L) :
    (s.put X v).cache = s.cache.cacheQuery X v := by
  simp [St.put, h]

theorem put_log (s : St L) (X : List UInt8) (v : Vector UInt8 L) : (s.put X v).log = s.log := by
  unfold St.put; split <;> rfl

theorem putAll_log : ∀ (s : St L) (es : List (List UInt8 × Vector UInt8 L)),
    (s.putAll es).log = s.log := by
  intro s es
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [St.putAll, List.foldl_cons] at ih ⊢
    rw [ih, put_log]

theorem length_expandMask : ∀ (m : List Bool) (ws : List (Vector UInt8 L)),
    (expandMask m ws).length = m.length := by
  intro m
  induction m with
  | nil => intro _; simp [expandMask]
  | cons b m ih => intro ws; cases b <;> simp [expandMask, ih]

def pend (pts : List (List UInt8)) (vs : List (Vector UInt8 L)) (Y : List UInt8) :
    Option (Vector UInt8 L) :=
  if Y ∈ pts then some (vs.getD (pts.idxOf Y) (Vector.replicate L 0)) else none

theorem pend_extract {X : List UInt8} (u : Vector UInt8 L) :
    ∀ (pts : List (List UInt8)) (ws : List (Vector UInt8 L)), X ∈ pts →
      ws.length + 1 = pts.length → ∀ Y, Y ≠ X →
      pend (pts.eraseIdx (pts.idxOf X)) ws Y = pend pts (ws.insertIdx (pts.idxOf X) u) Y
  | [], _, h, _, _, _ => by simp at h
  | p :: ps, ws, hX, hl, Y, hY => by
    by_cases hp : p = X
    · subst hp
      simp only [List.idxOf_cons_self, List.eraseIdx_cons_zero, List.insertIdx_zero, pend,
        List.mem_cons, hY, false_or, List.idxOf_cons_ne ps (Ne.symm hY), List.getD_cons_succ]
    · have hXps : X ∈ ps := by simpa [Ne.symm hp] using hX
      obtain ⟨w, ws, rfl⟩ : ∃ w ws', ws = w :: ws' := by
        cases ws with
        | nil => cases ps with
          | nil => simp at hXps
          | cons _ _ => simp at hl
        | cons w ws => exact ⟨w, ws, rfl⟩
      rw [List.idxOf_cons_ne ps hp, List.eraseIdx_cons_succ, List.insertIdx_succ_cons]
      by_cases hYp : Y = p
      · subst hYp; simp [pend]
      · have ih := pend_extract u ps ws hXps (by simpa using hl) Y hY
        unfold pend at ih ⊢
        simp only [List.mem_cons, hYp, false_or, List.idxOf_cons_ne _ (Ne.symm hYp),
          List.getD_cons_succ]
        exact ih

theorem getD_insertIdx_self {ws : List (Vector UInt8 L)} {i : ℕ} (hi : i ≤ ws.length)
    (u d : Vector UInt8 L) : (ws.insertIdx i u).getD i d = u := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_insertIdx_of_le_length hi]; omega),
    List.getElem_insertIdx_self]

theorem ovl_extract {lc : (hashSpec L).QueryCache} {pts : List (List UInt8)} {X : List UInt8}
    (hX : lc X = none) (hXp : X ∈ pts) {ws : List (Vector UInt8 L)}
    (hl : ws.length + 1 = pts.length) (u : Vector UInt8 L) (Y : List UInt8) :
    ovl (lc.cacheQuery X u) (pts.eraseIdx (pts.idxOf X)) ws Y =
      ovl lc pts (ws.insertIdx (pts.idxOf X) u) Y := by
  have hi : pts.idxOf X < pts.length := List.idxOf_lt_length_iff.2 hXp
  by_cases hY : Y = X
  · subst hY
    simp only [ovl, QueryCache.cacheQuery_self, hX, hXp, ite_true]
    rw [getD_insertIdx_self (by omega)]
  · have := pend_extract u pts ws hXp hl Y hY
    unfold ovl
    rw [QueryCache.cacheQuery_of_ne _ _ hY]
    cases lc Y with
    | some v => rfl
    | none => exact this

section Steps

variable {ls : St L} {pts : List (List UInt8)} {es : List (Vector UInt8 L) → St L}
  {β : Type} {Gs : Vector UInt8 L → St L → ProbComp β} {F : Vector UInt8 L → St L → ProbComp β}

theorem step_cached (hI : SwapInvP ls pts es) {X : List UInt8} {v : Vector UInt8 L}
    (hX : ls.cache X = some v) (ex : St L → ProbComp (Vector UInt8 L × St L))
    (hex : ∀ s : St L, s.cache X = some v → ex s = pure (v, s))
    (hGF : ContRel SwapInv Gs F) :
    (sampleBlocks L pts.length >>= fun vs => ex (es vs) >>= fun z => Gs z.1 z.2) =ᵈ
      ((pure (v, ls) : ProbComp _) >>= fun z => F z.1 z.2) := by
  rw [pure_bind]
  refine (OracleComp.EvalDistEq.bind_congr_of_support _ (g := fun vs => Gs v (es vs))
    fun vs hvs => ?_).trans (hGF v ls _ es ⟨pts, rfl, hI⟩)
  have hl := length_of_mem_support_sampleBlocks hvs
  have hc : (es vs).cache X = some v := by rw [(hI vs hl).1]; simp [ovl, hX]
  rw [hex _ hc, pure_bind]

theorem step_pending (hI : SwapInvP ls pts es) {X : List UInt8} (hX : ls.cache X = none)
    (hXp : X ∈ pts) (ex : St L → ProbComp (Vector UInt8 L × St L))
    (hex : ∀ s : St L, ∀ v, s.cache X = some v → ex s = pure (v, s))
    (hGF : ContRel SwapInv Gs F) :
    (sampleBlocks L pts.length >>= fun vs => ex (es vs) >>= fun z => Gs z.1 z.2) =ᵈ
      ((($ᵗ Vector UInt8 L : ProbComp _) >>= fun v => pure (v, ls.put X v)) >>=
        fun z => F z.1 z.2) := by
  have hi : pts.idxOf X < pts.length := List.idxOf_lt_length_iff.2 hXp
  refine (OracleComp.EvalDistEq.bind_congr_of_support _
    (g := fun vs => Gs (vs.getD (pts.idxOf X) (Vector.replicate L 0)) (es vs))
    fun vs hvs => ?_).trans ?_
  · have hl := length_of_mem_support_sampleBlocks hvs
    have hc : (es vs).cache X = some (vs.getD (pts.idxOf X) (Vector.replicate L 0)) := by
      rw [(hI vs hl).1]; simp [ovl, hX, hXp]
    rw [hex _ _ hc, pure_bind]
  refine (sampleBlocks_extract (pts.idxOf X) pts.length hi _).trans ?_
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun u => ?_
  refine (OracleComp.EvalDistEq.bind_congr_of_support _
    (g := fun ws => Gs u (es (ws.insertIdx (pts.idxOf X) u))) fun ws hws => ?_).trans ?_
  · have hl := length_of_mem_support_sampleBlocks hws
    rw [getD_insertIdx_self (by omega)]
  refine hGF u (ls.put X u) (pts.length - 1) _ ⟨pts.eraseIdx (pts.idxOf X),
    List.length_eraseIdx_of_lt hi, fun ws hws => ?_⟩
  have hl : (ws.insertIdx (pts.idxOf X) u).length = pts.length := by
    rw [List.length_insertIdx_of_le_length (by rw [hws, List.length_eraseIdx_of_lt hi]; omega)]
    rw [hws, List.length_eraseIdx_of_lt hi]; omega
  obtain ⟨h1, h2⟩ := hI _ hl
  refine ⟨fun Y => ?_, by rw [h2, put_log]⟩
  rw [h1, put_cache_of_none hX, ovl_extract hX hXp (by rw [hws, List.length_eraseIdx_of_lt hi]; omega)]

theorem step_plain (hI : SwapInvP ls pts es) {X : List UInt8} (hX : ls.cache X = none)
    (hXp : X ∉ pts) (ex : St L → ProbComp (Vector UInt8 L × St L))
    (hex : ∀ s : St L, s.cache X = none →
      ex s = ($ᵗ Vector UInt8 L : ProbComp _) >>= fun v => pure (v, s.put X v))
    (hGF : ContRel SwapInv Gs F) :
    (sampleBlocks L pts.length >>= fun vs => ex (es vs) >>= fun z => Gs z.1 z.2) =ᵈ
      ((($ᵗ Vector UInt8 L : ProbComp _) >>= fun v => pure (v, ls.put X v)) >>=
        fun z => F z.1 z.2) := by
  refine (OracleComp.EvalDistEq.bind_congr_of_support _
    (g := fun vs => ($ᵗ Vector UInt8 L : ProbComp _) >>= fun v => Gs v ((es vs).put X v))
    fun vs hvs => ?_).trans ?_
  · have hl := length_of_mem_support_sampleBlocks hvs
    have hc : (es vs).cache X = none := by
      rw [(hI vs hl).1]; exact ovl_none_iff.2 ⟨hX, hXp⟩
    rw [hex _ hc, bind_assoc]
    simp only [pure_bind]
    exact EvalDistEq.refl _
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun v => hGF v (ls.put X v) pts.length _
    ⟨pts, rfl, fun vs hvs => ?_⟩
  obtain ⟨h1, h2⟩ := hI vs hvs
  refine ⟨fun Y => ?_, by rw [put_log, h2, put_log]⟩
  rw [put_cache_ovl h1 hX hXp v Y, put_cache_of_none hX]

theorem sampleBlocks_split {γ : Type} (m c : ℕ)
    (K : List (Vector UInt8 L) → List (Vector UInt8 L) → ProbComp γ) :
    (sampleBlocks L m >>= fun vs => sampleBlocks L c >>= fun ws => K vs ws) =ᵈ
      (sampleBlocks L (m + c) >>= fun us => K (us.take m) (us.drop m)) := by
  rw [sampleBlocks_add]
  simp only [bind_assoc, pure_bind]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun vs hvs => ?_
  have hl := length_of_mem_support_sampleBlocks hvs
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun ws _ => ?_
  rw [List.take_left' hl, List.drop_left' hl]

theorem step_prog (hI : SwapInvP ls pts es) {X : List UInt8} (hX : ls.cache X = none)
    (hXp : X ∉ pts) (B : ℕ) (mod : St L → Vector UInt8 L → St L → St L)
    (hmc : ∀ s h t, (mod s h t).cache = t.cache) (hml : ∀ s h t, (mod s h t).log = t.log)
    (ex : St L → ProbComp (Vector UInt8 L × St L))
    (hex : ∀ s : St L, s.cache X = none →
      ex s = ($ᵗ Vector UInt8 L : ProbComp _) >>= fun h => sampleBlocks L B >>= fun bs =>
        pure (h, mod s h ((s.put X h).putAll (blockEntries h bs))))
    (hGF : ContRel SwapInv Gs F) :
    (sampleBlocks L pts.length >>= fun vs => ex (es vs) >>= fun z => Gs z.1 z.2) =ᵈ
      ((($ᵗ Vector UInt8 L : ProbComp _) >>= fun v => pure (v, ls.put X v)) >>=
        fun z => F z.1 z.2) := by
  set Φ : List (Vector UInt8 L) → Vector UInt8 L → List (Vector UInt8 L) → St L :=
    fun vs h bs => mod (es vs) h (((es vs).put X h).putAll (blockEntries h bs)) with hΦ
  refine (OracleComp.EvalDistEq.bind_congr_of_support _
    (g := fun vs => ($ᵗ Vector UInt8 L : ProbComp _) >>= fun h => sampleBlocks L B >>= fun bs =>
      Gs h (Φ vs h bs)) fun vs hvs => ?_).trans ?_
  · have hl := length_of_mem_support_sampleBlocks hvs
    have hc : (es vs).cache X = none := by
      rw [(hI vs hl).1]; exact ovl_none_iff.2 ⟨hX, hXp⟩
    rw [hex _ hc]
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.refl _
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun h => ?_
  set lc' := ls.cache.cacheQuery X h with hlc'
  set mk := maskFrom lc' h pts 0 B with hmk
  have hmkl : mk.length = B := length_maskFrom B pts 0
  have hcnt : mk.count true = (freshFrom lc' h pts 0 B).length := count_maskFrom B pts 0
  refine (OracleComp.EvalDistEq.bind_congr_of_support _
    (g := fun vs => sampleBlocks L (mk.count true) >>= fun ws => Gs h (Φ vs h (expandMask mk ws)))
    fun vs hvs => ?_).trans ?_
  · have hl := length_of_mem_support_sampleBlocks hvs
    have ht := put_cache_ovl (hI vs hl).1 hX hXp h
    rw [show sampleBlocks L B = sampleBlocks L mk.length by rw [hmkl]]
    refine sampleBlocks_mask mk (fun bs => Gs h (Φ vs h bs)) fun bs hbs => ?_
    have e := putAll_blocks_mask h bs 0 _ lc' pts vs ht hl
    rw [hbs, hmkl] at e
    simp only [hΦ, blockEntries]
    rw [e]
  refine (sampleBlocks_split pts.length (mk.count true)
    (fun vs ws => Gs h (Φ vs h (expandMask mk ws)))).trans ?_
  refine hGF h (ls.put X h) _ _ ⟨pts ++ freshFrom lc' h pts 0 B, by simp [hcnt], fun us hus => ?_⟩
  have hvs : (us.take pts.length).length = pts.length := by
    rw [List.length_take]; simp at hus; omega
  have hws : (us.drop pts.length).length = mk.count true := by
    rw [List.length_drop, hcnt]; simp at hus; omega
  obtain ⟨h1, h2⟩ := hI _ hvs
  have ht := put_cache_ovl h1 hX hXp h
  refine ⟨fun Y => ?_, ?_⟩
  · simp only [hΦ, hmc, blockEntries]
    rw [putAll_blocks h _ 0 _ lc' pts _ ht hvs Y, length_expandMask, hmkl,
      ← hmk, filterMask_expandMask mk _ hws, List.take_append_drop, put_cache_of_none hX]
  · simp only [hΦ, hml, putAll_log, put_log, h2]

end Steps

section Handlers

variable {s : St L} {X : List UInt8}

theorem hashLazy_run_some {v : Vector UInt8 L} (h : s.cache X = some v) :
    (hashLazy X).run s = pure (v, s) := by
  simp [hashLazy, h]

theorem hashLazy_run_none (h : s.cache X = none) :
    (hashLazy X).run s = ($ᵗ Vector UInt8 L : ProbComp _) >>= fun v => pure (v, s.put X v) := by
  simp [hashLazy, h]

theorem hashEager_run_some (B : ℕ) {v : Vector UInt8 L} (h : s.cache X = some v) :
    (hashEager B X).run s = pure (v, s) := by
  simp [hashEager, h]

theorem hashEager_run_plain (B : ℕ) (h : s.cache X = none) (hM : isMPrime L X = false) :
    (hashEager B X).run s = ($ᵗ Vector UInt8 L : ProbComp _) >>= fun v => pure (v, s.put X v) := by
  simp [hashEager, h, hM]

open Classical in
theorem hashEager_run_prog (B : ℕ) (h : s.cache X = none) (hM : isMPrime L X = true) :
    (hashEager B X).run s = ($ᵗ Vector UInt8 L : ProbComp _) >>= fun h => sampleBlocks L B >>=
      fun bs => pure (h, { ((s.put X h).putAll (blockEntries h bs)) with
        bad := s.bad || decide (s.seedHit h) }) := by
  simp [hashEager, h, hM]

theorem progEager_run_some (B : ℕ) {v : Vector UInt8 L} (h : s.cache X = some v) :
    (progEager B X).run s = pure (v, s) := by
  simp [progEager, h]

theorem progEager_run_none (B : ℕ) (h : s.cache X = none) :
    (progEager B X).run s = ($ᵗ Vector UInt8 L : ProbComp _) >>= fun h => sampleBlocks L B >>=
      fun bs => pure (h, (s.put X h).putAll (blockEntries h bs)) := by
  simp [progEager, h]

end Handlers

theorem coupled_hashEager (B : ℕ) (X : List UInt8) :
    Coupled SwapInv (hashEager (L := L) B X) (hashLazy X) := by
  intro ls m es hI β Gs F hGF
  obtain ⟨pts, rfl, hI⟩ := hI
  cases hX : ls.cache X with
  | some v =>
    rw [hashLazy_run_some hX]
    exact step_cached hI hX _ (fun s hs => hashEager_run_some B hs) hGF
  | none =>
    rw [hashLazy_run_none hX]
    by_cases hXp : X ∈ pts
    · exact step_pending hI hX hXp _ (fun s v hs => hashEager_run_some B hs) hGF
    · cases hM : isMPrime L X
      · exact step_plain hI hX hXp _ (fun s hs => hashEager_run_plain B hs hM) hGF
      · classical
        exact step_prog hI hX hXp B
          (fun s h t => { t with bad := s.bad || decide (s.seedHit h) })
          (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ (fun s hs => hashEager_run_prog B hs hM) hGF

theorem coupled_progEager (B : ℕ) (X : List UInt8) :
    Coupled SwapInv (progEager (L := L) B X) (progLazy X) := by
  intro ls m es hI β Gs F hGF
  obtain ⟨pts, rfl, hI⟩ := hI
  show _ =ᵈ ((hashLazy X).run ls >>= _)
  cases hX : ls.cache X with
  | some v =>
    rw [hashLazy_run_some hX]
    exact step_cached hI hX _ (fun s hs => progEager_run_some B hs) hGF
  | none =>
    rw [hashLazy_run_none hX]
    by_cases hXp : X ∈ pts
    · exact step_pending hI hX hXp _ (fun s v hs => progEager_run_some B hs) hGF
    · exact step_prog hI hX hXp B (fun _ _ t => t) (fun _ _ _ => rfl) (fun _ _ _ => rfl) _
        (fun s hs => progEager_run_none B hs) hGF

theorem coupled_baseB (B : ℕ) (t : (ExtSpec L).Domain) :
    Coupled SwapInv (baseB (hashEager B) (progEager B) t) (baseB hashLazy progLazy t) := by
  rcases t with ((k | X) | M') | q
  · exact Coupled.lift (liftM (unifSpec.query k))
  · exact coupled_hashEager B X
  · exact coupled_progEager B M'
  · refine Coupled.modify fun ls m es hI => ?_
    obtain ⟨pts, hm, hI⟩ := hI
    exact ⟨pts, hm, fun vs hvs => ⟨(hI vs hvs).1, by simp [(hI vs hvs).2]⟩⟩

theorem coupled_outerB (B : ℕ) (sign : List UInt8 → OracleComp (ExtSpec L) (List UInt8))
    (t : (ForgerOracles L).Domain) :
    Coupled SwapInv (outerB (hashEager B) (progEager B) sign t) (outerB hashLazy progLazy sign t) := by
  rcases t with t | M
  · exact coupled_baseB B (.inl (.inl t))
  · exact Coupled.simulateQ (coupled_baseB B) (sign M)

theorem game_swap (B : ℕ) (sign : List UInt8 → OracleComp (ExtSpec L) (List UInt8)) {G : ProbComp RsaKey}
    (adv : SignatureAlg.UnforgeableAdversary (scheme L G)) (pk : PublicKey) :
    (fun z => (z.1, z.2.log)) <$> game (outerB (hashEager B) (progEager B) sign) adv pk =ᵈ
      (fun z => (z.1, z.2.log)) <$> game (outerB hashLazy progLazy sign) adv pk := by
  have h := (Coupled.simulateQ (coupled_outerB B sign) (gameO adv pk)).map_eq St.log St.log
    (fun ls m es hI vs hvs => by
      obtain ⟨pts, hm, hI⟩ := hI
      exact (hI vs (by rw [length_of_mem_support_sampleBlocks hvs, hm])).2)
    (ls := St.init) (m := 0) (es := fun _ => St.init)
    ⟨[], rfl, fun vs _ => ⟨fun X => by simp [ovl, St.init], rfl⟩⟩
  simpa [game, sampleBlocks_zero] using h

theorem prEvent_win_swap (B : ℕ) (sign : List UInt8 → OracleComp (ExtSpec L) (List UInt8))
    {G : ProbComp RsaKey} (adv : SignatureAlg.UnforgeableAdversary (scheme L G)) (pk : PublicKey) :
    Pr{let z ← game (outerB (hashEager B) (progEager B) sign) adv pk}[Win z] =
      Pr{let z ← game (outerB hashLazy progLazy sign) adv pk}[Win z] := by
  have := (game_swap B sign adv pk).prEvent_eq (fun w => w.1.2.2.1 = true ∧ w.1.1 ∉ w.2.map Prod.fst)
  simp only [prEvent_map] at this
  exact this

theorem prEvent_coll_swap (B : ℕ) (sign : List UInt8 → OracleComp (ExtSpec L) (List UInt8))
    {G : ProbComp RsaKey} (adv : SignatureAlg.UnforgeableAdversary (scheme L G)) (pk : PublicKey) :
    Pr{let z ← game (outerB (hashEager B) (progEager B) sign) adv pk}[Coll z] =
      Pr{let z ← game (outerB hashLazy progLazy sign) adv pk}[Coll z] := by
  have := (game_swap B sign adv pk).prEvent_eq (fun w => ∃ q ∈ w.2, q.1 ≠ w.1.1 ∧ q.2 = w.1.2.2.2)
  simp only [prEvent_map] at this
  exact this

end RsaPss.Proofs.Euf
