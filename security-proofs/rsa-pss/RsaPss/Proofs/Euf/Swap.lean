module

import all RsaPss.Proofs.Euf.Lists
import all RsaPss.Proofs.Euf.Bridge
import all IntegerEncoding
import IntegerEncodingTheorems
import Mathlib.Data.List.GetD

open OracleSpec OracleComp

namespace RsaPss.Proofs.Euf

open Reduction

variable {L : ℕ}

def ovl (c : (hashSpec L).QueryCache) (pts : List (List UInt8)) (vs : List (Vector UInt8 L))
    (X : List UInt8) : Option (Vector UInt8 L) :=
  match c X with
  | some v => some v
  | none => if X ∈ pts then some (vs.getD (pts.idxOf X) (Vector.replicate L 0)) else none

theorem ovl_none_iff {c : (hashSpec L).QueryCache} {pts vs X} :
    ovl c pts vs X = none ↔ c X = none ∧ X ∉ pts := by
  unfold ovl
  cases c X <;> simp

theorem ovl_append {c : (hashSpec L).QueryCache} {pts vs} {p : List UInt8} {b : Vector UInt8 L}
    (hp : p ∉ pts) (hv : vs.length = pts.length) (X : List UInt8) :
    ovl c (pts ++ [p]) (vs ++ [b]) X =
      match c X with
      | some v => some v
      | none => if X = p then some b else ovl c pts vs X := by
  unfold ovl
  cases hX : c X with
  | some v => rfl
  | none =>
    simp only
    by_cases hXp : X = p
    · subst hXp
      simp only [List.mem_append, List.mem_singleton, or_true, ite_true, hp, ite_false]
      rw [List.idxOf_append_of_notMem hp]
      simp [hv]
    · by_cases hXm : X ∈ pts
      · simp only [List.mem_append, hXm, true_or, ite_true, hXp, ite_false]
        rw [List.idxOf_append_of_mem hXm, List.getD_append _ _ _ _ (by
          rw [hv]; exact List.idxOf_lt_length_iff.2 hXm)]
      · simp [hXm, hXp]

open Classical in
noncomputable def maskFrom (lc : (hashSpec L).QueryCache) (h : Vector UInt8 L) :
    List (List UInt8) → ℕ → ℕ → List Bool
  | _, _, 0 => []
  | pts, c, k + 1 =>
    if lc (blockPt h c) = none ∧ blockPt h c ∉ pts then
      true :: maskFrom lc h (pts ++ [blockPt h c]) (c + 1) k
    else false :: maskFrom lc h pts (c + 1) k

open Classical in
noncomputable def freshFrom (lc : (hashSpec L).QueryCache) (h : Vector UInt8 L) :
    List (List UInt8) → ℕ → ℕ → List (List UInt8)
  | _, _, 0 => []
  | pts, c, k + 1 =>
    if lc (blockPt h c) = none ∧ blockPt h c ∉ pts then
      blockPt h c :: freshFrom lc h (pts ++ [blockPt h c]) (c + 1) k
    else freshFrom lc h pts (c + 1) k

theorem length_maskFrom {lc : (hashSpec L).QueryCache} {h : Vector UInt8 L} :
    ∀ (k : ℕ) (pts : List (List UInt8)) (c : ℕ), (maskFrom lc h pts c k).length = k := by
  intro k
  induction k with
  | zero => intro _ _; simp [maskFrom]
  | succ k ih => intro pts c; unfold maskFrom; split <;> simp [ih]

theorem count_maskFrom {lc : (hashSpec L).QueryCache} {h : Vector UInt8 L} :
    ∀ (k : ℕ) (pts : List (List UInt8)) (c : ℕ),
      (maskFrom lc h pts c k).count true = (freshFrom lc h pts c k).length := by
  intro k
  induction k with
  | zero => intro _ _; simp [maskFrom, freshFrom]
  | succ k ih => intro pts c; unfold maskFrom freshFrom; split <;> simp [ih]

theorem filterMask_expandMask : ∀ (m : List Bool) (ws : List (Vector UInt8 L)),
    ws.length = m.count true → filterMask m (expandMask m ws) = ws := by
  intro m
  induction m with
  | nil => intro ws h; simp at h; simp [h, filterMask]
  | cons b m ih =>
    intro ws h
    cases b with
    | true =>
      obtain ⟨w, ws, rfl⟩ : ∃ w ws', ws = w :: ws' := by
        cases ws with
        | nil => simp at h
        | cons w ws => exact ⟨w, ws, rfl⟩
      simp only [expandMask, List.headD_cons, List.tail_cons, filterMask]
      rw [ih ws (by simpa using h)]
    | false =>
      simp only [expandMask, filterMask]
      exact ih ws (by simpa using h)

theorem blockPt_injective {h : Vector UInt8 L} {c c' : ℕ} (hc : c < 256 ^ 4) (hc' : c' < 256 ^ 4)
    (he : blockPt h c = blockPt h c') : c = c' := by
  unfold blockPt at he
  have h1 := Spec.Modarith.i2osp_isSome_of_lt hc
  have h2 := Spec.Modarith.i2osp_isSome_of_lt hc'
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨C', hC'⟩ := Option.isSome_iff_exists.1 h2
  rw [hC, hC'] at he
  simp only [Option.getD_some, List.append_cancel_left_eq] at he
  rw [← Spec.Modarith.os2ip_i2osp hC, ← Spec.Modarith.os2ip_i2osp hC', he]

theorem put_cache_ovl {t : St L} {lc : (hashSpec L).QueryCache} {pts vs}
    (ht : ∀ X, t.cache X = ovl lc pts vs X) {X : List UInt8} (hX : lc X = none) (hXp : X ∉ pts)
    (v : Vector UInt8 L) :
    ∀ Y, (t.put X v).cache Y = ovl (lc.cacheQuery X v) pts vs Y := by
  have h0 : t.cache X = none := by rw [ht]; exact ovl_none_iff.2 ⟨hX, hXp⟩
  intro Y
  simp only [St.put, h0]
  by_cases hY : Y = X
  · subst hY; simp [ovl]
  · rw [QueryCache.cacheQuery_of_ne _ _ hY, ht]
    unfold ovl
    rw [QueryCache.cacheQuery_of_ne _ _ hY]

theorem put_cache_ovl_append {t : St L} {lc : (hashSpec L).QueryCache} {pts vs}
    (ht : ∀ X, t.cache X = ovl lc pts vs X) (hv : vs.length = pts.length) {p : List UInt8}
    (hp : lc p = none) (hpp : p ∉ pts) (b : Vector UInt8 L) :
    ∀ X, (t.put p b).cache X = ovl lc (pts ++ [p]) (vs ++ [b]) X := by
  intro X
  rw [put_cache_ovl ht hp hpp b X, ovl_append hpp hv X]
  by_cases hX : X = p
  · subst hX; simp [ovl, hp]
  · unfold ovl
    rw [QueryCache.cacheQuery_of_ne _ _ hX]
    cases lc X <;> simp [hX]

theorem put_noop {t : St L} {X : List UInt8} (h0 : t.cache X ≠ none) (v : Vector UInt8 L) :
    t.put X v = t := by
  unfold St.put
  cases hc' : t.cache X with
  | none => exact absurd hc' h0
  | some _ => rfl

theorem putAll_blocks (h : Vector UInt8 L) : ∀ (bs : List (Vector UInt8 L)) (c : ℕ) (t : St L)
    (lc : (hashSpec L).QueryCache) (pts : List (List UInt8)) (vs : List (Vector UInt8 L)),
    (∀ X, t.cache X = ovl lc pts vs X) → vs.length = pts.length →
    ∀ X, (t.putAll (blockEntriesFrom h c bs)).cache X =
      ovl lc (pts ++ freshFrom lc h pts c bs.length)
        (vs ++ filterMask (maskFrom lc h pts c bs.length) bs) X := by
  intro bs
  induction bs with
  | nil => intro c t lc pts vs ht _ X; simp [St.putAll, blockEntriesFrom, freshFrom, maskFrom,
      filterMask, ht]
  | cons b bs ih =>
    intro c t lc pts vs ht hv X
    have hput : t.putAll (blockEntriesFrom h c (b :: bs)) =
        (t.put (blockPt h c) b).putAll (blockEntriesFrom h (c + 1) bs) := rfl
    rw [hput]
    classical
    by_cases hf : lc (blockPt h c) = none ∧ blockPt h c ∉ pts
    · have ht' := put_cache_ovl_append ht hv hf.1 hf.2 b
      rw [ih (c + 1) _ lc (pts ++ [blockPt h c]) (vs ++ [b]) ht' (by simp [hv]) X]
      simp only [List.length_cons, freshFrom, maskFrom, hf, not_false_eq_true, and_self, ite_true,
        filterMask, List.append_assoc, List.cons_append, List.nil_append]
    · have h0 : t.cache (blockPt h c) ≠ none := by
        rw [ht]; intro hn; exact hf (ovl_none_iff.1 hn)
      rw [put_noop h0, ih (c + 1) t lc pts vs ht hv X]
      simp only [List.length_cons, freshFrom, maskFrom, hf, ite_false, filterMask]

theorem putAll_blocks_mask (h : Vector UInt8 L) : ∀ (bs : List (Vector UInt8 L)) (c : ℕ)
    (t : St L) (lc : (hashSpec L).QueryCache) (pts : List (List UInt8))
    (vs : List (Vector UInt8 L)),
    (∀ X, t.cache X = ovl lc pts vs X) → vs.length = pts.length →
    t.putAll (blockEntriesFrom h c bs) = t.putAll (blockEntriesFrom h c
      (expandMask (maskFrom lc h pts c bs.length)
        (filterMask (maskFrom lc h pts c bs.length) bs))) := by
  intro bs
  induction bs with
  | nil => intro c t lc pts vs _ _; simp [maskFrom, filterMask, expandMask, blockEntriesFrom]
  | cons b bs ih =>
    intro c t lc pts vs ht hv
    classical
    by_cases hf : lc (blockPt h c) = none ∧ blockPt h c ∉ pts
    · have ht' := put_cache_ovl_append ht hv hf.1 hf.2 b
      have e := ih (c + 1) _ lc (pts ++ [blockPt h c]) (vs ++ [b]) ht' (by simp [hv])
      simp only [List.length_cons, maskFrom, hf, not_false_eq_true, and_self, ite_true,
        filterMask, expandMask, List.headD_cons, List.tail_cons]
      exact e
    · have h0 : t.cache (blockPt h c) ≠ none := by
        rw [ht]; intro hn; exact hf (ovl_none_iff.1 hn)
      have e := ih (c + 1) t lc pts vs ht hv
      simp only [List.length_cons, maskFrom, hf, ite_false, filterMask, expandMask]
      show (t.put (blockPt h c) b).putAll _ = (t.put (blockPt h c) _).putAll _
      rw [put_noop h0, put_noop h0]
      exact e

end RsaPss.Proofs.Euf
