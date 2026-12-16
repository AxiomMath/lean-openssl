module

public import EcGroupBinary
public import EcGroupOrder

@[expose] public section

/-!
# The points of a binary curve over a finite field: a list of them, Lagrange and a bound

Over a field `K` whose elements a list `elems` holds once each, `allPoints elems` lists every
point of the curve once: `O`, and for each `x` the `y`s on the curve, at most two
(`y_eq_or_eq_neg`). So its length `#E` is at most `2·#K + 1` (`length_allPoints_le`), and
`[#E]P = O` for every point (`smul_length_allPoints`, `EcGroupOrder`'s Lagrange on the points of
the curve, a commutative group by `EcGroupBinary`).
-/

set_option autoImplicit false

namespace Spec.EcGroup.Binary

open Lean.Grind
open CharTwoCurve (a b)

variable {K : Type} [Field K] [IsCharP K 2] [CharTwoCurve K] [DecidableEq K]

instance onCurve_decidable : DecidablePred (OnCurve (K := K)) := fun P =>
  match P with
  | .zero => isTrue trivial
  | .aff x y => inferInstanceAs (Decidable (y * y + x * y = x * x * x + a * x * x + b))

/-- The `y`s of `elems` with `(x, y)` on the curve. -/
def column (elems : List K) (x : K) : List K := elems.filter fun y => decide (OnCurve (.aff x y))

/-- `O`, and the points `(x, y)` of the curve with `x` and `y` in `elems`. -/
def allPoints (elems : List K) : List (Point K) :=
  .zero :: elems.flatMap fun x => (column elems x).map (.aff x)

theorem onCurve_of_mem_column {elems : List K} {x y : K} (h : y ∈ column elems x) :
    OnCurve (.aff x y) := by
  simp only [column, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

theorem onCurve_of_mem {elems : List K} {P : Point K} (h : P ∈ allPoints elems) : OnCurve P := by
  simp only [allPoints, List.mem_cons, List.mem_flatMap, List.mem_map] at h
  rcases h with rfl | ⟨x, -, y, hy, rfl⟩
  · trivial
  · exact onCurve_of_mem_column hy

theorem mem_allPoints {elems : List K} (hall : ∀ x : K, x ∈ elems) {P : Point K} (hP : OnCurve P) :
    P ∈ allPoints elems := by
  cases P with
  | zero => exact List.mem_cons_self ..
  | aff x y =>
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hall x, List.mem_map.mpr ⟨y, ?_, rfl⟩⟩)
    simp only [column, List.mem_filter, decide_eq_true_eq]
    exact ⟨hall y, hP⟩

theorem nodup_allPoints {elems : List K} (he : elems.Nodup) : (allPoints elems).Nodup := by
  have hcol : ∀ x, ((column elems x).map (Point.aff x)).Nodup := fun x =>
    List.Pairwise.map _ (fun y₁ y₂ hne e => hne (by cases e; rfl)) (List.Pairwise.filter _ he)
  have hfm : (elems.flatMap fun x => (column elems x).map (Point.aff x)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    refine ⟨fun x _ => hcol x, List.Pairwise.imp ?_ he⟩
    intro x₁ x₂ hne P h₁ Q h₂ e
    simp only [List.mem_map] at h₁ h₂
    obtain ⟨y₁, -, rfl⟩ := h₁
    obtain ⟨y₂, -, rfl⟩ := h₂
    cases e
    exact hne rfl
  refine List.nodup_cons.mpr ⟨?_, hfm⟩
  intro hm
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hm
  obtain ⟨y, -, e⟩ := List.mem_map.mp hx
  cases e

/-- A list of distinct `y`s, any two equal or `x` apart, has at most two. -/
theorem length_le_two {x : K} : ∀ (l : List K), l.Nodup →
    (∀ y ∈ l, ∀ y' ∈ l, y = y' ∨ y = x + y') → l.length ≤ 2
  | [], _, _ | [_], _, _ | [_, _], _, _ => by simp
  | y₁ :: y₂ :: y₃ :: _, hl, h => by
    exfalso
    simp only [List.nodup_cons, List.mem_cons, _root_.not_or] at hl
    obtain ⟨⟨h12, h13, -⟩, ⟨h23, -⟩, -⟩ := hl
    have e2 := (h y₂ (by simp) y₁ (by simp)).resolve_left (Ne.symm h12)
    have e3 := (h y₃ (by simp) y₁ (by simp)).resolve_left (fun e => h13 e.symm)
    exact h23 (e2.trans e3.symm)

theorem length_column_le {elems : List K} (he : elems.Nodup) (x : K) : (column elems x).length ≤ 2 :=
  length_le_two _ (List.Pairwise.filter _ he) fun y hy y' hy' => by
    rcases y_eq_or_eq_neg (onCurve_of_mem_column hy) (onCurve_of_mem_column hy') with e | e
    · exact Or.inl e
    · exact Or.inr e

/-- **At most `2·#K + 1` points.** -/
theorem length_allPoints_le {elems : List K} (he : elems.Nodup) :
    (allPoints elems).length ≤ 2 * elems.length + 1 := by
  simp only [allPoints, List.length_cons, List.length_flatMap, List.length_map]
  suffices ∀ l : List K, (l.map fun x => (column elems x).length).sum ≤ 2 * l.length by
    have := this elems; omega
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := length_column_le he x
    omega

/-! ## Lagrange on the points of the curve -/

/-- A point of the curve. -/
abbrev CPoint (K : Type) [Field K] [IsCharP K 2] [CharTwoCurve K] := {P : Point K // OnCurve P}

/-- The group law on the points of the curve. -/
def cadd (P Q : CPoint K) : CPoint K := ⟨add P.1 Q.1, onCurve_add P.2 Q.2⟩
def cneg (P : CPoint K) : CPoint K := ⟨neg P.1, onCurve_neg P.2⟩
def czero : CPoint K := ⟨.zero, trivial⟩
def csmul (n : Nat) (P : CPoint K) : CPoint K := ⟨smul n P.1, onCurve_smul n P.2⟩

theorem claws : Spec.EcGroup.Order.Laws (cadd (K := K)) czero cneg csmul where
  add_comm P Q := Subtype.ext (add_comm P.1 Q.1)
  add_assoc P Q R := Subtype.ext (add_assoc P.2 Q.2 R.2)
  zero_add P := Subtype.ext (zero_add P.1)
  add_neg P := Subtype.ext (add_neg P.1)
  smul_zero P := rfl
  smul_succ n P := rfl

/-- **The points of the curve, listed once**: at most `2·#K + 1` of them. -/
theorem exists_list {elems : List K} (he : elems.Nodup) (hall : ∀ x : K, x ∈ elems) :
    ∃ l : List (CPoint K), l.Nodup ∧ (∀ Q, Q ∈ l) ∧ l.length ≤ 2 * elems.length + 1 := by
  let f : Point K → Option (CPoint K) := fun P => if h : OnCurve P then some ⟨P, h⟩ else none
  let l : List (CPoint K) := (allPoints elems).filterMap f
  have hf : ∀ P (Q : CPoint K), f P = some Q → Q.1 = P := by
    intro P Q h
    simp only [f] at h
    split at h
    · cases h; rfl
    · cases h
  have hl : l.Nodup := by
    refine List.Pairwise.filterMap f ?_ (nodup_allPoints he)
    intro P P' hne Q hQ Q' hQ' e
    subst e
    exact hne ((hf P Q hQ).symm.trans (hf P' Q hQ'))
  have hmem : ∀ Q : CPoint K, Q ∈ l := by
    intro Q
    refine List.mem_filterMap.mpr ⟨Q.1, mem_allPoints hall Q.2, ?_⟩
    simp only [f, Q.2, dite_true]
  exact ⟨l, hl, hmem, Nat.le_trans (List.length_filterMap_le _ _) (length_allPoints_le he)⟩

/-- **Lagrange, with the bound**: some `0 < N ≤ 2·#K + 1` has `[N]P = O` for every point `P` of
the curve (`N = #E`, the points of the curve listed once). -/
theorem exists_smul_eq_zero {elems : List K} (he : elems.Nodup) (hall : ∀ x : K, x ∈ elems) :
    ∃ N, 0 < N ∧ N ≤ 2 * elems.length + 1 ∧ ∀ P : Point K, OnCurve P → smul N P = .zero := by
  obtain ⟨l, hl, hmem, hb⟩ := exists_list he hall
  refine ⟨l.length, List.length_pos_of_mem (hmem czero), hb, fun P hP => ?_⟩
  exact congrArg Subtype.val (claws.smul_length_eq_zero l hl hmem ⟨P, hP⟩)

end Spec.EcGroup.Binary
