module

import all RsaPss.Proofs.Euf.BadBound
import all RsaPss.Proofs.Euf.ProgStep
import IntegerEncodingTheorems
import CeilDivTheorems

open OracleSpec OracleComp
open scoped ENNReal
open Spec.Modarith

namespace RsaPss.Proofs.Euf

open Reduction

variable {L : ℕ}

theorem lookup_append (T T' : Table L) (X : List UInt8) :
    lookup (T ++ T') X = (lookup T X).or (lookup T' X) := by
  simp only [lookup, List.find?_append]
  cases T.find? (fun e => decide (e.1 = X)) <;> simp

theorem lookup_single (Y X : List UInt8) (v : Vector UInt8 L) (t : Option (Nat × Nat)) :
    lookup [(Y, v, t)] X = if Y = X then some v else none := by
  by_cases h : Y = X <;> simp [lookup, List.find?, h]

theorem mem_of_lookup {T : Table L} {X : List UInt8} {v : Vector UInt8 L}
    (h : lookup T X = some v) : ∃ t, (X, v, t) ∈ T := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨⟨Y, w, t⟩, hf, rfl⟩ := h
  have hY := List.find?_some hf
  simp only [decide_eq_true_eq] at hY
  subst hY
  exact ⟨t, List.mem_of_find?_eq_some hf⟩

theorem lookup_mgfEntries_of_nodup {l : List (List UInt8 × Vector UInt8 L)}
    (hl : (l.map Prod.fst).Nodup) {b : List UInt8 × Vector UInt8 L} (hb : b ∈ l) :
    lookup (mgfEntries l) b.1 = some b.2 := by
  induction l with
  | nil => cases hb
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
    simp only [mgfEntries, List.map_cons] at ih ⊢
    rw [show (a.1, a.2, none) :: List.map (fun b => (b.1, b.2, none)) l =
      [(a.1, a.2, none)] ++ List.map (fun b => (b.1, b.2, none)) l from rfl,
      lookup_append, lookup_single]
    rcases List.mem_cons.1 hb with rfl | hb
    · simp
    · have hne : a.1 ≠ b.1 := fun h => hl.1 ⟨b, hb, h.symm⟩
      simp [hne, ih hl.2 hb]

theorem put_cache_or (s : St L) (X : List UInt8) (v : Vector UInt8 L) (Y : List UInt8) :
    (s.put X v).cache Y = (s.cache Y).or (if X = Y then some v else none) := by
  unfold St.put
  cases hX : s.cache X with
  | some w =>
    simp only
    by_cases h : X = Y
    · subst h; simp [hX]
    · simp [h]
  | none =>
    simp only
    by_cases h : X = Y
    · subst h; simp [hX, QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm h)]; simp [h]

theorem cache_put_rel {s : St L} {T : Table L} (hc : ∀ Y, s.cache Y = lookup T Y)
    (X : List UInt8) (v : Vector UInt8 L) (t : Option (Nat × Nat)) :
    ∀ Y, (s.put X v).cache Y = lookup (T ++ [(X, v, t)]) Y := by
  intro Y
  rw [put_cache_or, lookup_append, lookup_single, hc]

theorem cache_putAll_rel : ∀ (es : List (List UInt8 × Vector UInt8 L)) {s : St L} {T : Table L},
    (∀ Y, s.cache Y = lookup T Y) → ∀ Y, (s.putAll es).cache Y = lookup (T ++ mgfEntries es) Y
  | [], s, T, hc => by simpa [St.putAll, mgfEntries] using hc
  | e :: es, s, T, hc => by
    have h1 := cache_put_rel hc e.1 e.2 none
    have h2 := cache_putAll_rel es h1
    intro Y
    simp only [St.putAll, List.foldl_cons] at h2 ⊢
    rw [h2 Y]
    simp [mgfEntries, List.append_assoc]

theorem putAll_log' (s : St L) (es : List (List UInt8 × Vector UInt8 L)) :
    (s.putAll es).log = s.log := putAll_log s es

theorem length_blockPt (h : Vector UInt8 L) {c : ℕ} (hc : c < 2 ^ 32) :
    (blockPt h c).length = L + 4 := by
  have hs : (I2OSP(c, 4)).isSome := i2osp_isSome_of_lt (by norm_num at hc ⊢; omega)
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 hs
  simp [blockPt, hC, length_i2osp hC]

theorem blockPt_inj (h : Vector UInt8 L) {c c' : ℕ} (hc : c < 2 ^ 32) (hc' : c' < 2 ^ 32)
    (he : blockPt h c = blockPt h c') : c = c' := by
  have hs : (I2OSP(c, 4)).isSome := i2osp_isSome_of_lt (by norm_num at hc ⊢; omega)
  have hs' : (I2OSP(c', 4)).isSome := i2osp_isSome_of_lt (by norm_num at hc' ⊢; omega)
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨C', hC'⟩ := Option.isSome_iff_exists.1 hs'
  simp only [blockPt, hC, hC', Option.getD_some, List.append_cancel_left_eq] at he
  rw [← os2ip_i2osp hC, ← os2ip_i2osp hC', he]

theorem take_blockPt (h : Vector UInt8 L) (c : ℕ) : (blockPt h c).take L = h.toList := by
  simp [blockPt]

theorem cache_blockPt_none {s : St L} {h : Vector UInt8 L} (hs : ¬ s.seedHit h) {c : ℕ}
    (hc : c < 2 ^ 32) : s.cache (blockPt h c) = none := by
  by_contra hne
  exact hs ⟨blockPt h c, Option.ne_none_iff_isSome.1 hne, length_blockPt h hc, take_blockPt h c⟩

theorem mgfBlocks_lt (hL : 0 < L) {n : ℕ} (hsize : bits n ≤ 16384) : mgfBlocks L n < 2 ^ 32 := by
  have h1 := Program.blocks_le (L := L) (n := n) hL
  have h2 : maskLen L n ≤ emLen n := by unfold maskLen; omega
  have h3 : emLen n ≤ 2048 := by
    show Spec.ceilDiv (bits n - 1) 8 ≤ 2048
    exact (Spec.ceilDiv_le_iff (by norm_num)).2 (by omega)
  omega

theorem programWith_snd (L n y : ℕ) (salt u : List UInt8) :
    (programWith L n y salt u).2 = (List.range (mgfBlocks L n)).map fun c =>
      (blockPt (programWith L n y salt u).1 c, Program.pBlock L n y salt u c) := by
  rw [Program.programWith_eq]; rfl

theorem programWith_eq_blockEntries (L n y : ℕ) (salt u : List UInt8) :
    (programWith L n y salt u).2 = blockEntries (programWith L n y salt u).1
      ((List.range (mgfBlocks L n)).map (Program.pBlock L n y salt u)) := by
  rw [programWith_snd, blockEntries, Program.blockEntriesFrom_eq]
  simp only [List.length_map, List.length_range, Nat.zero_add]
  refine List.map_congr_left fun c hc => ?_
  rw [List.mem_range] at hc
  simp [List.getD_eq_getElem?_getD, hc]

theorem length_programWith_blocks (L n y : ℕ) (salt u : List UInt8) :
    ((List.range (mgfBlocks L n)).map (Program.pBlock L n y salt u)).length = mgfBlocks L n := by
  simp

theorem nodup_programWith (hL : 0 < L) {n : ℕ} (hsize : bits n ≤ 16384) (y : ℕ)
    (salt u : List UInt8) : ((programWith L n y salt u).2.map Prod.fst).Nodup := by
  rw [programWith_snd, List.map_map]
  refine List.Nodup.map_on (fun c hc c' hc' he => ?_) List.nodup_range
  rw [List.mem_range] at hc hc'
  have hB := mgfBlocks_lt hL hsize (n := n)
  exact blockPt_inj _ (by omega) (by omega) he

theorem mem_programWith_blocks {L n y : ℕ} {salt u : List UInt8}
    {b : List UInt8 × Vector UInt8 L} (hb : b ∈ (programWith L n y salt u).2) :
    ∃ c < mgfBlocks L n, b.1 = blockPt (programWith L n y salt u).1 c := by
  rw [programWith_snd] at hb
  simp only [List.mem_map, List.mem_range] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  exact ⟨c, hc, rfl⟩

variable (n e yStar : ℕ)

def EmbOK (T : Table L) (X : List UInt8) (h : Vector UInt8 L) (x y : ℕ) : Prop :=
  x < n ∧ validRep n y = true ∧ y = repOf n e yStar x ∧
    ∃ u : List UInt8, (programWith L n y (X.drop (L + 8)) u).1 = h ∧
      ∀ b ∈ (programWith L n y (X.drop (L + 8)) u).2, lookup T b.1 = some b.2

structure TabRel (s : St L) (T : Table L) : Prop where
  cache : ∀ X, s.cache X = lookup T X
  emb : ∀ X h x y, (X, h, some (x, y)) ∈ T → EmbOK n e yStar T X h x y
  signed : ∀ X h, (X, h, none) ∈ T → isMPrime L X = true →
    ∃ q ∈ s.log, ∃ salt : Vector UInt8 L, X = mPrime q.2 salt

theorem tabRel_init : TabRel n e yStar (St.init : St L) [] := by
  refine ⟨fun X => ?_, ?_, ?_⟩ <;> simp [St.init, lookup]

theorem EmbOK.append {T : Table L} {X h x y} (hE : EmbOK n e yStar T X h x y) (T' : Table L) :
    EmbOK n e yStar (T ++ T') X h x y := by
  obtain ⟨h1, h2, h3, u, h4, h5⟩ := hE
  exact ⟨h1, h2, h3, u, h4, fun b hb => by rw [lookup_append, h5 b hb]; rfl⟩

theorem mem_mgfEntries {es : List (List UInt8 × Vector UInt8 L)} {X : List UInt8}
    {h : Vector UInt8 L} {t : Option (Nat × Nat)} (hm : (X, h, t) ∈ mgfEntries es) : t = none ∧ (X, h) ∈ es := by
  simp only [mgfEntries, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨b, hb, rfl, rfl, rfl⟩ := hm
  exact ⟨rfl, hb⟩

variable {n e yStar}

theorem TabRel.put_adv {s : St L} {T : Table L} (hR : TabRel n e yStar s T) {X : List UInt8}
    (hM : isMPrime L X = false) (v : Vector UInt8 L) :
    TabRel n e yStar (s.put X v) (T ++ [(X, v, none)]) := by
  refine ⟨cache_put_rel hR.cache X v none, fun Y h x y hm => ?_, fun Y h hm hshape => ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · exact (hR.emb Y h x y hm).append n e yStar _
    · simp at hm
  · rcases List.mem_append.1 hm with hm | hm
    · rw [put_log]; exact hR.signed Y h hm hshape
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      simp [hM] at hshape

theorem lookup_prog_blocks {s : St L} {T : Table L} (hcache : ∀ Y, s.cache Y = lookup T Y)
    (hL : 0 < L) (hsize : bits n ≤ 16384) {X : List UInt8} (hX : X.length = 2 * L + 8) (y : ℕ)
    (salt u : List UInt8) (hs : ¬ s.seedHit (programWith L n y salt u).1) (embedding : Option (Nat × Nat)) :
    ∀ b ∈ (programWith L n y salt u).2,
      lookup (T ++ [(X, (programWith L n y salt u).1, embedding)] ++
        mgfEntries (programWith L n y salt u).2) b.1 = some b.2 := by
  set o := programWith L n y salt u
  have hB := mgfBlocks_lt hL hsize (n := n)
  have hfresh : ∀ b ∈ o.2, lookup T b.1 = none := by
    intro b hb
    obtain ⟨c, hc, hbc⟩ := mem_programWith_blocks hb
    rw [hbc, ← hcache]
    exact cache_blockPt_none hs (by omega)
  intro b hb
  obtain ⟨c, hc, hbc⟩ := mem_programWith_blocks hb
  have hXb : X ≠ b.1 := by
    intro h; have := length_blockPt o.1 (c := c) (by omega); rw [← hbc, ← h] at this; omega
  rw [lookup_append, lookup_append, hfresh b hb, lookup_single,
    ite_eq_right_iff.2 (fun h => absurd h hXb)]
  simp only [Option.none_or]
  exact lookup_mgfEntries_of_nodup (nodup_programWith hL hsize y salt u) hb

theorem TabRel.prog {s : St L} {T : Table L} (hR : TabRel n e yStar s T) (hL : 0 < L)
    (hsize : bits n ≤ 16384) {X : List UInt8} (hX : X.length = 2 * L + 8) (y : ℕ)
    (salt u : List UInt8) (hs : ¬ s.seedHit (programWith L n y salt u).1) (embedding : Option (Nat × Nat))
    (hemb : ∀ x y', embedding = some (x, y') → y' = y ∧ salt = X.drop (L + 8) ∧ x < n ∧
      validRep n y = true ∧ y = repOf n e yStar x)
    (log : List (List UInt8 × Vector UInt8 L))
    (hlog : s.log <+: log)
    (hsig : embedding = none → ∃ q ∈ log, ∃ salt : Vector UInt8 L, X = mPrime q.2 salt) :
    TabRel n e yStar
      { ((s.put X (programWith L n y salt u).1).putAll (programWith L n y salt u).2) with
        log := log }
      (T ++ [(X, (programWith L n y salt u).1, embedding)] ++ mgfEntries (programWith L n y salt u).2) := by
  set o := programWith L n y salt u
  have hB := mgfBlocks_lt hL hsize (n := n)
  have hblk := lookup_prog_blocks hR.cache hL hsize hX y salt u hs embedding
  have hc : ∀ Y, ({ ((s.put X o.1).putAll o.2) with log := log } : St L).cache Y =
      lookup (T ++ [(X, o.1, embedding)] ++ mgfEntries o.2) Y :=
    cache_putAll_rel o.2 (cache_put_rel hR.cache X o.1 embedding)
  refine ⟨hc, fun Y h x y' hm => ?_, fun Y h hm hshape => ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · rw [List.append_assoc]; exact (hR.emb Y h x y' hm).append n e yStar _
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, htag⟩ := hm
        obtain ⟨rfl, hsalt, h1, h2, h3⟩ := hemb x y' htag.symm
        exact ⟨h1, h2, h3, u, by rw [← hsalt], fun b hb => by rw [← hsalt] at hb; exact hblk b hb⟩
    · exact absurd (mem_mgfEntries hm).1 (by simp)
  · rcases List.mem_append.1 hm with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨q, hq, hq'⟩ := hR.signed Y h hm hshape
        exact ⟨q, hlog.subset hq, hq'⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, htag⟩ := hm
        exact hsig htag.symm
    · obtain ⟨-, hm⟩ := mem_mgfEntries hm
      obtain ⟨c, hc, hbc⟩ := mem_programWith_blocks hm
      simp only at hbc
      simp only [isMPrime, Bool.and_eq_true, beq_iff_eq] at hshape
      rw [hbc, length_blockPt _ (by omega)] at hshape
      omega

end RsaPss.Proofs.Euf
