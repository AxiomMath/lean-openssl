module

public import EcGroupOrder

@[expose] public section

/-!
# Lagrange for subgroups, from lists

`EcGroupOrder`'s groups. A subgroup `S`, listed once, divides the length of every list `l` without
repeats that is closed under translation by `S` (`length_dvd_of_closed`), and so the number of
points (`length_dvd`, and `length_dvd_of_subgroup` with the arguments in another order): `l` is
the disjoint union of the cosets `X + S` of its points.

For two points `P` of order `a` and `Q` with `[b]Q = O`, the grid `[i]P + [j]Q` (`i < a`, `j < b`,
`grid`) is such a subgroup, so `a·b` divides the number of points (`mul_dvd_length`), once it has
no repeats: by `nodup_grid`, when no `[j]Q` with `0 < j < b` is a multiple of `P`.
-/

set_option autoImplicit false

namespace Spec.EcGroup.Order

variable {α : Type} [DecidableEq α] {add : α → α → α} {zero : α} {neg : α → α}
  {smul : Nat → α → α}

theorem length_filter_add {β : Type} (f : β → Bool) :
    ∀ l : List β, l.length = (l.filter f).length + (l.filter fun x => !f x).length
  | [] => rfl
  | x :: l => by
    have := length_filter_add f l
    cases hx : f x <;> simp [List.filter_cons, hx] <;> omega

/-- The points `[i]P + [j]Q`, `i < a`, `j < b`, as `[k / b]P + [k % b]Q` for `k < ab`. -/
def grid (add : α → α → α) (smul : Nat → α → α) (a b : Nat) (P Q : α) : List α :=
  (List.range (a * b)).map fun k => add (smul (k / b) P) (smul (k % b) Q)

theorem length_grid (a b : Nat) (P Q : α) : (grid add smul a b P Q).length = a * b := by
  simp [grid]

theorem mem_grid {a b : Nat} {P Q X : α} :
    X ∈ grid add smul a b P Q ↔ ∃ i < a, ∃ j < b, X = add (smul i P) (smul j Q) := by
  simp only [grid, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    exact ⟨k / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), k % b, Nat.mod_lt _ hb, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    refine ⟨i * b + j, ?_, ?_⟩
    · have : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
      rw [Nat.succ_mul] at this; omega
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

namespace Laws

variable (h : Laws add zero neg smul)
include h

/-- **Cosets partition**: a subgroup `S` (listed once, with `0`, sums and negatives) divides the
length of a list without repeats that `+ s` maps into itself for every `s ∈ S`. -/
theorem length_dvd_of_closed (S : List α) (hS : S.Nodup) (h0 : zero ∈ S)
    (hadd : ∀ s ∈ S, ∀ t ∈ S, add s t ∈ S) (hneg : ∀ s ∈ S, neg s ∈ S) :
    ∀ (l : List α), l.Nodup → (∀ X ∈ l, ∀ s ∈ S, add X s ∈ l) → S.length ∣ l.length := by
  intro l
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    intro hl hcl
    match l, hn with
    | [], hn => subst hn; exact Nat.dvd_zero _
    | X :: l₀, hn =>
      have hX : X ∈ X :: l₀ := List.mem_cons_self
      let C := S.map (add X)
      have hCnd : C.Nodup :=
        List.Pairwise.map _ (fun a b hab e => hab (h.add_left_cancel e)) hS
      have hCsub : ∀ c ∈ C, c ∈ X :: l₀ := fun c hc => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
        exact hcl X hX s hs
      let l' := (X :: l₀).filter fun Y => Y ∉ C
      have hl' : l'.Nodup := hl.filter _
      have hcl' : ∀ Y ∈ l', ∀ s ∈ S, add Y s ∈ l' := by
        intro Y hY s hs
        simp only [l', List.mem_filter, decide_eq_true_eq] at hY ⊢
        refine ⟨hcl Y hY.1 s hs, fun hc => hY.2 ?_⟩
        obtain ⟨t, ht, e⟩ := List.mem_map.mp hc
        refine List.mem_map.mpr ⟨add t (neg s), hadd t ht _ (hneg s hs), ?_⟩
        rw [← h.add_assoc, e, h.add_assoc, h.add_neg, h.add_zero]
      have hperm : List.Perm ((X :: l₀).filter fun Y => Y ∈ C) C := by
        rw [List.perm_ext_iff_of_nodup (hl.filter _) hCnd]
        intro c
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun hc => hc.2, fun hc => ⟨hCsub c hc, hc⟩⟩
      have hlen : (X :: l₀).length = S.length + l'.length := by
        rw [length_filter_add (fun Y => decide (Y ∈ C)), hperm.length_eq,
          List.length_map]
        simp only [l', Bool.not, decide_not]
      have hlt : l'.length < n := by
        rw [← hn, hlen]
        have : 0 < S.length := List.length_pos_of_mem h0
        omega
      rw [← hn, hlen]
      exact Nat.dvd_add (Nat.dvd_refl _) (ih _ hlt l' rfl hl' hcl')

/-- **Lagrange for subgroups**: `l` lists every point once, so a subgroup `S` divides `#l`. -/
theorem length_dvd (S : List α) (hS : S.Nodup) (h0 : zero ∈ S)
    (hadd : ∀ s ∈ S, ∀ t ∈ S, add s t ∈ S) (hneg : ∀ s ∈ S, neg s ∈ S)
    (l : List α) (hl : l.Nodup) (hall : ∀ Q, Q ∈ l) : S.length ∣ l.length :=
  h.length_dvd_of_closed S hS h0 hadd hneg l hl (fun _ _ _ _ => hall _)

/-- The neutral element's only inverse: `P + Q = O` makes `Q = −P`. -/
theorem eq_neg_of_add_eq_zero {P Q : α} (e : add P Q = zero) : Q = neg P :=
  h.add_left_cancel (P := P) (by rw [e, h.add_neg])

theorem smul_add_mod {a : Nat} {P : α} (hP : smul a P = zero) (i i' : Nat) :
    add (smul i P) (smul i' P) = smul ((i + i') % a) P := by
  rw [← h.smul_add, h.smul_mod hP]

/-- **Two points of orders `a` and `b`**: when their grid `[i]P + [j]Q` has no repeats, `a·b`
divides the number of points. -/
theorem mul_dvd_length {a b : Nat} {P Q : α} (ha : 0 < a) (hb : 0 < b)
    (hP : smul a P = zero) (hQ : smul b Q = zero) (hnd : (grid add smul a b P Q).Nodup)
    (l : List α) (hl : l.Nodup) (hall : ∀ R, R ∈ l) : a * b ∣ l.length := by
  rw [← length_grid a b P Q]
  refine h.length_dvd _ hnd ?_ ?_ ?_ l hl hall
  · exact mem_grid.mpr ⟨0, ha, 0, hb, by rw [h.smul_zero, h.smul_zero, h.zero_add]⟩
  · intro s hs t ht
    obtain ⟨i, -, j, -, rfl⟩ := mem_grid.mp hs
    obtain ⟨i', -, j', -, rfl⟩ := mem_grid.mp ht
    refine mem_grid.mpr ⟨(i + i') % a, Nat.mod_lt _ ha, (j + j') % b, Nat.mod_lt _ hb, ?_⟩
    rw [← h.smul_add_mod hP, ← h.smul_add_mod hQ, h.add_assoc, h.add_left_comm (smul j Q),
      ← h.add_assoc]
  · intro s hs
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_grid.mp hs
    refine mem_grid.mpr ⟨(a - i) % a, Nat.mod_lt _ ha, (b - j) % b, Nat.mod_lt _ hb, ?_⟩
    apply Eq.symm
    apply h.eq_neg_of_add_eq_zero
    rw [h.add_assoc, h.add_left_comm (smul j Q), ← h.add_assoc, h.smul_add_mod hP,
      h.smul_add_mod hQ, show (i + (a - i) % a) % a = 0 by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' (by omega), Nat.mod_self],
      show (j + (b - j) % b) % b = 0 by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' (by omega), Nat.mod_self],
      h.smul_zero, h.smul_zero, h.zero_add]

/-- The grid has no repeats when `P` has order `a` and no `[j]Q`, `0 < j < b`, is a multiple of
`P`. -/
theorem nodup_grid {a b : Nat} {P Q : α} (ha : 0 < a) (hb : 0 < b)
    (hP : smul a P = zero) (hQ : smul b Q = zero)
    (hord : ∀ k, 0 < k → k < a → smul k P ≠ zero)
    (hind : ∀ j, 0 < j → j < b → ∀ i < a, smul j Q ≠ smul i P) :
    (grid add smul a b P Q).Nodup := by
  apply List.Pairwise.map _ _ (List.Pairwise.and_mem.mp List.pairwise_lt_range)
  intro k k' ⟨hk, hk', hlt⟩ e
  rw [List.mem_range] at hk hk'
  have hka : k / b < a := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hka' : k' / b < a := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj := Nat.mod_lt k hb
  have hj' := Nat.mod_lt k' hb
  -- add `[a − k/b]P + [b − k'%b]Q` to both sides
  have e2 := congrArg (add (add (smul (a - k / b) P) (smul (b - k' % b) Q))) e
  have reorg : ∀ i j i' j', add (add (smul i' P) (smul j' Q)) (add (smul i P) (smul j Q)) =
      add (smul ((i' + i) % a) P) (smul ((j' + j) % b) Q) := by
    intro i j i' j'
    rw [← h.smul_add_mod hP, ← h.smul_add_mod hQ, h.add_assoc, h.add_left_comm (smul j' Q),
      ← h.add_assoc]
  rw [reorg, reorg, show (a - k / b + k / b) % a = 0 by rw [Nat.sub_add_cancel (by omega),
    Nat.mod_self], show (b - k' % b + k' % b) % b = 0 by rw [Nat.sub_add_cancel (by omega),
    Nat.mod_self], h.smul_zero, h.zero_add, h.smul_zero, h.add_zero] at e2
  -- `[e]P = [d]Q`, with `i, j` and `i', j'` the coordinates of `k` and `k'`
  have hk2 := Nat.div_add_mod k b
  have hk2' := Nat.div_add_mod k' b
  generalize k / b = i, k % b = j, k' / b = i', k' % b = j' at *
  have hne : ¬ (i = i' ∧ j = j') := by
    rintro ⟨rfl, rfl⟩; omega
  by_cases hd : (b - j' + j) % b = 0
  · have hjj : j = j' := by
      rcases Nat.lt_or_ge j j' with h1 | h1
      · rw [Nat.mod_eq_of_lt (by omega)] at hd; omega
      · rw [show b - j' + j = b + (j - j') by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at hd; omega
    rw [hd, h.smul_zero] at e2
    have hii : (a - i + i') % a = 0 := by
      apply Classical.byContradiction; intro hne'
      exact hord _ (Nat.pos_of_ne_zero hne') (Nat.mod_lt _ ha) e2.symm
    have : i = i' := by
      rcases Nat.lt_or_ge i' i with h1 | h1
      · rw [Nat.mod_eq_of_lt (by omega)] at hii; omega
      · rw [show a - i + i' = a + (i' - i) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at hii; omega
    exact hne ⟨this, hjj⟩
  · exact hind _ (Nat.pos_of_ne_zero hd) (Nat.mod_lt _ hb) _ (Nat.mod_lt _ ha) e2

/-- **Lagrange for subgroups**, in the form `namedBinaryCurveOrder` asks for. -/
theorem length_dvd_of_subgroup (l : List α) (hl : l.Nodup) (hall : ∀ X, X ∈ l)
    (S : List α) (hS : S.Nodup) (hz : zero ∈ S) (hadd : ∀ X ∈ S, ∀ Y ∈ S, add X Y ∈ S)
    (hneg : ∀ X ∈ S, neg X ∈ S) : S.length ∣ l.length :=
  h.length_dvd S hS hz hadd hneg l hl hall

end Laws

end Spec.EcGroup.Order
