module

public import EcGroupOrder

@[expose] public section

/-!
# The two-part of a finite commutative group with one point of order two

`EcGroupOrder`'s groups, listed once by `l`, with a single point `T` of order `2` (an ordinary
binary curve's `(0, √b)`). If `2^j` divides `#l`, then `T` is `[2^(j-1)]V` for some `V`
(`exists_smul_two_pow_eq`): the doublings `H k` of the group halve it while `T` is in them
(`length_halve`, each fibre `{X, X + T}`), and a group of even order has a point of order two
(`exists_order_two`, the others paired with their negatives), which is `T`.
-/

set_option autoImplicit false

namespace Spec.EcGroup.Order

variable {α : Type} [DecidableEq α] {add : α → α → α} {zero : α} {neg : α → α}
  {smul : Nat → α → α}

/-! ## Counting -/

theorem sum_zero {β : Type} : ∀ (B : List β), (B.map fun _ => (0 : Nat)).sum = 0
  | [] => rfl
  | _ :: B => by simp only [List.map_cons, List.sum_cons, sum_zero B]

theorem sum_indicator {β : Type} [DecidableEq β] (x : β) :
    ∀ (B : List β), B.Nodup → x ∈ B → (B.map fun b => if x = b then 1 else 0).sum = 1
  | [], _, h => absurd h (List.not_mem_nil)
  | b :: B, hB, hx => by
    rw [List.nodup_cons] at hB
    simp only [List.map_cons, List.sum_cons]
    by_cases e : x = b
    · subst e
      have : (B.map fun b => if x = b then 1 else 0).sum = 0 := by
        suffices ∀ C : List β, x ∉ C → (C.map fun b => if x = b then 1 else 0).sum = 0
          from this B hB.1
        intro C hC
        induction C with
        | nil => rfl
        | cons y C ih =>
          simp only [List.mem_cons, _root_.not_or] at hC
          simp only [List.map_cons, List.sum_cons, if_neg hC.1, ih hC.2, Nat.zero_add]
      simp [this]
    · have hx' : x ∈ B := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h e
        · exact h
      simp only [if_neg e, sum_indicator x B hB.2 hx', Nat.zero_add]

/-- **Counting by fibres**: `A`'s length is the sum over `B` of the lengths of the fibres. -/
theorem length_eq_sum_filter {β : Type} [DecidableEq β] (f : α → β) (B : List β) (hB : B.Nodup) :
    ∀ (A : List α), (∀ a ∈ A, f a ∈ B) →
      A.length = (B.map fun b => (A.filter fun a => f a == b).length).sum
  | [], _ => by
    simp only [List.length_nil, List.filter_nil]
    exact (sum_zero B).symm
  | a :: A, hA => by
    have ih := length_eq_sum_filter f B hB A (fun x hx => hA x (List.mem_cons_of_mem _ hx))
    have hs := sum_indicator (f a) B hB (hA a (List.mem_cons_self ..))
    have split : ∀ C : List β, (C.map fun b => ((a :: A).filter fun a => f a == b).length).sum =
        (C.map fun b => (A.filter fun a => f a == b).length).sum +
          (C.map fun b => if f a = b then 1 else 0).sum := by
      intro C
      induction C with
      | nil => rfl
      | cons b C ihC =>
        rw [List.map_cons, List.sum_cons, ihC, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, List.filter_cons]
        by_cases e : f a = b
        · rw [if_pos (by simpa using e), if_pos e, List.length_cons]; omega
        · rw [if_neg (by simpa using e), if_neg e]; omega
    rw [split, hs, ← ih, List.length_cons]

/-- A list without repeats of two distinct points, and only those, has two. -/
theorem length_eq_two {X₀ X₁ : α} (hne : X₀ ≠ X₁) :
    ∀ (F : List α), F.Nodup → X₀ ∈ F → X₁ ∈ F → (∀ X ∈ F, X = X₀ ∨ X = X₁) → F.length = 2
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | [x], _, h₀, h₁, _ => by
    simp only [List.mem_singleton] at h₀ h₁; exact absurd (h₀.trans h₁.symm) hne
  | [_, _], _, _, _, _ => rfl
  | x :: y :: z :: _, hF, _, _, hall => by
    exfalso
    simp only [List.nodup_cons, List.mem_cons, _root_.not_or] at hF
    obtain ⟨⟨hxy, hxz, -⟩, ⟨hyz, -⟩, -⟩ := hF
    rcases hall x (by simp) with ex | ex <;> rcases hall y (by simp) with ey | ey <;>
      rcases hall z (by simp) with ez | ez <;> simp_all

namespace Laws

variable (h : Laws add zero neg smul)
include h

theorem neg_add_eq (P Q : α) (e : add P Q = zero) : Q = neg P := by
  apply h.add_left_cancel (P := P)
  rw [e, h.add_neg]

theorem add_cancel_right {P Q R : α} (e : add P R = add Q R) : P = Q := by
  rw [h.add_comm P, h.add_comm Q] at e; exact h.add_left_cancel e

/-- Doubling is additive. -/
theorem dbl_add (P Q : α) : add (add P Q) (add P Q) = add (add P P) (add Q Q) := by
  rw [h.add_assoc, h.add_left_comm Q P Q, ← h.add_assoc]

/-! ## A group of even order has a point of order two -/

/-- Points of `A` but `zero` are not their own negatives: `A` (closed under `neg`) has odd length
with `zero`, even without. -/
theorem length_parity :
    ∀ (n : Nat) (A : List α), A.length = n → A.Nodup → (∀ X ∈ A, neg X ∈ A) →
      (∀ X ∈ A, X ≠ zero → X ≠ neg X) → (A.length % 2 = if zero ∈ A then 1 else 0) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro A hn hA hneg hno
    by_cases hX : ∃ X ∈ A, X ≠ zero
    · obtain ⟨X, hXA, hX0⟩ := hX
      have hnX := hno X hXA hX0
      have hnXA : neg X ∈ A.erase X := (List.mem_erase_of_ne (Ne.symm hnX)).mpr (hneg X hXA)
      let A' := (A.erase X).erase (neg X)
      have hA'n : A'.length + 2 = n := by
        show ((A.erase X).erase (neg X)).length + 2 = n
        have e1 := List.length_erase_of_mem hXA
        have e2 := List.length_erase_of_mem hnXA
        have := List.length_pos_of_mem hXA
        have := List.length_pos_of_mem hnXA
        omega
      have hA'nd : A'.Nodup := (hA.erase X).erase (neg X)
      have hmem : ∀ Y, Y ∈ A' ↔ Y ∈ A ∧ Y ≠ X ∧ Y ≠ neg X := by
        intro Y
        constructor
        · intro hY
          have hY1 := (List.Nodup.mem_erase_iff (hA.erase X)).mp hY
          have hY2 := (List.Nodup.mem_erase_iff hA).mp hY1.2
          exact ⟨hY2.2, hY2.1, hY1.1⟩
        · rintro ⟨hYA, hYX, hYnX⟩
          exact (List.Nodup.mem_erase_iff (hA.erase X)).mpr ⟨hYnX,
            (List.Nodup.mem_erase_iff hA).mpr ⟨hYX, hYA⟩⟩
      have hnn : ∀ Y : α, neg (neg Y) = Y := fun Y =>
        (h.neg_add_eq (neg Y) Y (by rw [h.add_comm, h.add_neg])).symm
      have hneg' : ∀ Y ∈ A', neg Y ∈ A' := by
        intro Y hY
        obtain ⟨hYA, hYX, hYnX⟩ := (hmem Y).mp hY
        refine (hmem _).mpr ⟨hneg Y hYA, fun e => hYnX ?_, fun e => hYX ?_⟩
        · rw [← e, hnn]
        · rw [← hnn Y, e, hnn]
      have := ih A'.length (by omega) A' rfl hA'nd hneg'
        (fun Y hY => hno Y ((hmem Y).mp hY).1)
      have hz : zero ∈ A' ↔ zero ∈ A := by
        rw [hmem]
        constructor
        · exact fun h => h.1
        · intro hz
          refine ⟨hz, fun e => hX0 e.symm, fun e => hX0 ?_⟩
          rw [← hnn X, ← e]
          exact (h.neg_add_eq zero zero (h.zero_add zero)).symm
      rw [hn, ← hA'n]
      by_cases hzA : zero ∈ A
      · rw [if_pos (hz.mpr hzA)] at this; rw [if_pos hzA]; omega
      · rw [if_neg (fun e => hzA (hz.mp e))] at this; rw [if_neg hzA]; omega
    · have hsub : ∀ X ∈ A, X = zero := fun X hXA => by
        exact Classical.byContradiction fun e => hX ⟨X, hXA, e⟩
      cases A with
      | nil => simp
      | cons Y A =>
        cases A with
        | nil => simp [hsub Y (by simp)]
        | cons Z A =>
          exfalso
          have := hA
          simp only [List.nodup_cons, List.mem_cons, _root_.not_or] at this
          exact this.1.1 ((hsub Y (by simp)).trans (hsub Z (by simp)).symm)

/-- **A point of order two in a group of even order**: `A` lists the points of a subgroup once
(with `zero`, closed under `neg`). -/
theorem exists_order_two (A : List α) (hA : A.Nodup) (hz : zero ∈ A) (hneg : ∀ X ∈ A, neg X ∈ A)
    (he : A.length % 2 = 0) : ∃ X ∈ A, X ≠ zero ∧ add X X = zero := by
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ X ∈ A, X ≠ zero → X ≠ neg X := by
    intro X hXA hX e
    apply hno
    refine ⟨X, hXA, hX, ?_⟩
    conv => lhs; arg 2; rw [e]
    exact h.add_neg X
  have := h.length_parity A.length A rfl hA hneg hno'
  rw [if_pos hz] at this
  omega

theorem neg_add_distrib (P Q : α) : neg (add P Q) = add (neg P) (neg Q) := by
  symm
  apply h.neg_add_eq
  rw [h.add_assoc, h.add_left_comm Q (neg P), h.add_neg, h.add_zero, h.add_neg]

theorem sum_const_two {β : Type} (f : β → Nat) :
    ∀ (B : List β), (∀ b ∈ B, f b = 2) → (B.map f).sum = 2 * B.length
  | [], _ => rfl
  | b :: B, hB => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [hB b (List.mem_cons_self ..), sum_const_two f B (fun x hx => hB x (List.mem_cons_of_mem _ hx))]
    omega

/-- **Doubling halves a subgroup that has `T`**: its fibres are `{X, X + T}`, `T` the only point of
order two. `B` lists the doubles of `A`'s points once (as `l` lists every point). -/
theorem length_halve (l : List α) (hl : l.Nodup) (hall : ∀ X, X ∈ l) {T : α} (hT0 : T ≠ zero)
    (hTT : add T T = zero) (huniq : ∀ X, add X X = zero → X = zero ∨ X = T) (A : List α)
    (hA : A.Nodup) (hAT : ∀ X ∈ A, add X T ∈ A) :
    A.length = 2 * (l.filter fun Y => A.any fun X => add X X == Y).length := by
  let B := l.filter fun Y => A.any fun X => add X X == Y
  have hB : B.Nodup := List.Pairwise.filter _ hl
  have hmap : ∀ a ∈ A, (fun X => add X X) a ∈ B := by
    intro a ha
    refine List.mem_filter.mpr ⟨hall _, List.any_eq_true.mpr ⟨a, ha, by simp⟩⟩
  rw [length_eq_sum_filter (fun X => add X X) B hB A hmap]
  refine h.sum_const_two _ _ ?_
  intro b hb
  obtain ⟨-, hbA⟩ := List.mem_filter.mp hb
  obtain ⟨X₀, hX₀, e₀⟩ := List.any_eq_true.mp hbA
  simp only [beq_iff_eq] at e₀
  have hX₁ : add X₀ T ∈ A := hAT X₀ hX₀
  have hd₁ : add (add X₀ T) (add X₀ T) = b := by rw [h.dbl_add, hTT, h.add_zero, e₀]
  have hne : X₀ ≠ add X₀ T := by
    intro e
    apply hT0
    apply h.add_left_cancel (P := X₀)
    rw [h.add_zero]; exact e.symm
  refine length_eq_two (α := α) hne (A.filter fun a => add a a == b) (List.Pairwise.filter _ hA) ?_ ?_ ?_
  · exact List.mem_filter.mpr ⟨hX₀, by simp [e₀]⟩
  · exact List.mem_filter.mpr ⟨hX₁, by simp [hd₁]⟩
  · intro X hX
    obtain ⟨-, eX⟩ := List.mem_filter.mp hX
    simp only [beq_iff_eq] at eX
    have hD : add (add X (neg X₀)) (add X (neg X₀)) = zero := by
      rw [h.dbl_add, eX, ← h.neg_add_distrib, e₀, h.add_neg]
    rcases huniq _ hD with e | e
    · left
      have := congrArg (fun Y => add Y X₀) e
      rwa [h.add_assoc, h.add_comm (neg X₀), h.add_neg, h.add_zero, h.zero_add] at this
    · right
      have := congrArg (fun Y => add Y X₀) e
      rwa [h.add_assoc, h.add_comm (neg X₀), h.add_neg, h.add_zero, h.add_comm T] at this

/-- `l`'s points doubled `k` times, listed once. -/
def dbls (add : α → α → α) (l : List α) : Nat → List α
  | 0 => l
  | k + 1 => l.filter fun Y => (dbls add l k).any fun X => add X X == Y

theorem dbls_nodup {l : List α} (hl : l.Nodup) : ∀ k, (dbls add l k).Nodup
  | 0 => hl
  | _ + 1 => List.Pairwise.filter _ hl

theorem mem_dbls_succ {l : List α} (hall : ∀ X, X ∈ l) {k : Nat} {Y : α} :
    Y ∈ dbls add l (k + 1) ↔ ∃ X ∈ dbls add l k, add X X = Y := by
  simp only [dbls, List.mem_filter, List.any_eq_true, beq_iff_eq]
  exact ⟨fun h => h.2, fun h => ⟨hall Y, h⟩⟩

theorem dbls_add {l : List α} (hall : ∀ X, X ∈ l) :
    ∀ k, ∀ X ∈ dbls add l k, ∀ Y ∈ dbls add l k, add X Y ∈ dbls add l k
  | 0, _, _, _, _ => hall _
  | k + 1, X, hX, Y, hY => by
    obtain ⟨X', hX', rfl⟩ := (h.mem_dbls_succ hall).mp hX
    obtain ⟨Y', hY', rfl⟩ := (h.mem_dbls_succ hall).mp hY
    exact (h.mem_dbls_succ hall).mpr ⟨add X' Y', dbls_add hall k X' hX' Y' hY', h.dbl_add X' Y'⟩

theorem dbls_neg {l : List α} (hall : ∀ X, X ∈ l) : ∀ k, ∀ X ∈ dbls add l k, neg X ∈ dbls add l k
  | 0, _, _ => hall _
  | k + 1, X, hX => by
    obtain ⟨X', hX', rfl⟩ := (h.mem_dbls_succ hall).mp hX
    exact (h.mem_dbls_succ hall).mpr ⟨neg X', dbls_neg hall k X' hX', (h.neg_add_distrib X' X').symm⟩

theorem dbls_zero {l : List α} (hall : ∀ X, X ∈ l) : ∀ k, zero ∈ dbls add l k
  | 0 => hall _
  | k + 1 => (h.mem_dbls_succ hall).mpr ⟨zero, dbls_zero hall k, h.zero_add zero⟩

theorem smul_of_mem_dbls {l : List α} (hall : ∀ X, X ∈ l) :
    ∀ k, ∀ Y ∈ dbls add l k, ∃ V, smul (2 ^ k) V = Y
  | 0, Y, _ => ⟨Y, h.smul_one Y⟩
  | k + 1, Y, hY => by
    obtain ⟨X, hX, rfl⟩ := (h.mem_dbls_succ hall).mp hY
    obtain ⟨V, rfl⟩ := smul_of_mem_dbls hall k X hX
    exact ⟨V, by rw [Nat.pow_succ, Nat.mul_two, h.smul_add]⟩

/-- **The two-part**: in a group listed by `l` whose only point of order two is `T`, if `2^(j+1)`
divides `#l` then `T` is `[2^j]V` for some `V`. -/
theorem exists_smul_two_pow_eq (l : List α) (hl : l.Nodup) (hall : ∀ X, X ∈ l) {T : α}
    (hT0 : T ≠ zero) (hTT : add T T = zero) (huniq : ∀ X, add X X = zero → X = zero ∨ X = T)
    (j : Nat) (hj : 2 ^ (j + 1) ∣ l.length) : ∃ V, smul (2 ^ j) V = T := by
  have key : ∀ k, k ≤ j → T ∈ dbls add l k ∧ (dbls add l k).length * 2 ^ k = l.length := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hall T, by simp [dbls]⟩
    | succ k ih =>
      intro hk
      obtain ⟨hT, hlen⟩ := ih (by omega)
      have hhalf := h.length_halve l hl hall hT0 hTT huniq (dbls add l k) (h.dbls_nodup hl k)
        (fun X hX => h.dbls_add hall k X hX T hT)
      have hlen' : (dbls add l (k + 1)).length * 2 ^ (k + 1) = l.length := by
        rw [← hlen, hhalf, Nat.pow_succ]
        show (dbls add l (k + 1)).length * (2 ^ k * 2) = 2 * (dbls add l (k + 1)).length * 2 ^ k
        rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]
      refine ⟨?_, hlen'⟩
      have heven : (dbls add l (k + 1)).length % 2 = 0 := by
        have h1 : 2 * 2 ^ (k + 1) ∣ (dbls add l (k + 1)).length * 2 ^ (k + 1) := by
          rw [← Nat.pow_succ', hlen']; exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hj
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos _) h1)
      obtain ⟨X, hX, hX0, hXX⟩ := h.exists_order_two (dbls add l (k + 1)) (h.dbls_nodup hl _)
        (h.dbls_zero hall _) (h.dbls_neg hall _) heven
      rcases huniq X hXX with e | e
      · exact absurd e hX0
      · rwa [← e]
  exact h.smul_of_mem_dbls hall j T (key j (Nat.le_refl j)).1

end Laws

end Spec.EcGroup.Order
