module

@[expose] public section

/-!
# Orders in a finite commutative group, from a list of its points

A curve's points form a commutative group, given here by plain functions (`add`, `zero`, `neg`,
`smul`) and their laws (`Laws`), so that any of `theory/ecgroup`'s point types can use it.

- `smul_length_eq_zero`: **Lagrange.** If `l` lists every point once, `[#l]P = O` for every `P`.
  `Q ↦ P + Q` permutes `l`, so the sum of `l` is the sum of `l` plus `[#l]P`.
- `length_le_of_injective`: a list without repeats is no longer than a list that the injective
  image of each of its points lies in (a bound on the number of points).
- `dvd_of_smul_eq_zero`: `[q]G = O` with `G ≠ O` and `q` prime, then `[N]G = O` only if `q ∣ N`;
  `dvd_of_smul_ne_zero`: the same for a point `T` of order `h`.
-/

set_option autoImplicit false

namespace Spec.EcGroup.Order

variable {α : Type} {add : α → α → α} {zero : α} {neg : α → α} {smul : Nat → α → α}

/-- A commutative group's laws, and `smul n P` the sum of `n` copies of `P`. -/
structure Laws (add : α → α → α) (zero : α) (neg : α → α) (smul : Nat → α → α) : Prop where
  add_comm : ∀ P Q, add P Q = add Q P
  add_assoc : ∀ P Q R, add (add P Q) R = add P (add Q R)
  zero_add : ∀ P, add zero P = P
  add_neg : ∀ P, add P (neg P) = zero
  smul_zero : ∀ P, smul 0 P = zero
  smul_succ : ∀ n P, smul (n + 1) P = add (smul n P) P

namespace Laws

variable (h : Laws add zero neg smul)
include h

theorem add_zero (P : α) : add P zero = P := by rw [h.add_comm, h.zero_add]

theorem add_left_comm (P Q R : α) : add P (add Q R) = add Q (add P R) := by
  rw [← h.add_assoc, h.add_comm P Q, h.add_assoc]

theorem add_left_cancel {P Q R : α} (e : add P Q = add P R) : Q = R := by
  have e' := congrArg (add (neg P)) e
  rw [← h.add_assoc, ← h.add_assoc, h.add_comm (neg P) P, h.add_neg, h.zero_add, h.zero_add] at e'
  exact e'

theorem smul_one (P : α) : smul 1 P = P := by rw [h.smul_succ, h.smul_zero, h.zero_add]

theorem smul_add (m n : Nat) (P : α) : smul (m + n) P = add (smul m P) (smul n P) := by
  induction n with
  | zero => rw [Nat.add_zero, h.smul_zero, h.add_zero]
  | succ n ih => rw [← Nat.add_assoc, h.smul_succ, ih, h.add_assoc, ← h.smul_succ]

theorem smul_mul_eq_zero {m : Nat} {P : α} (e : smul m P = zero) (k : Nat) :
    smul (m * k) P = zero := by
  induction k with
  | zero => rw [Nat.mul_zero, h.smul_zero]
  | succ k ih => rw [Nat.mul_succ, h.smul_add, ih, e, h.zero_add]

/-- `[m]P = O`: `[n]P` depends on `n` modulo `m` only. -/
theorem smul_mod {m : Nat} {P : α} (e : smul m P = zero) (n : Nat) : smul n P = smul (n % m) P := by
  conv => lhs; rw [← Nat.mod_add_div n m]
  rw [h.smul_add, h.smul_mul_eq_zero e, h.add_zero]

theorem smul_gcd_eq_zero {P : α} (a b : Nat) (ha : smul a P = zero) (hb : smul b P = zero) :
    smul (Nat.gcd a b) P = zero := by
  induction a, b using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left]; exact hb
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    exact ih (by rw [← h.smul_mod ha]; exact hb) ha

/-- **The order of `G` divides `N`**: `[q]G = O` with `q` prime and `G ≠ O`. -/
theorem dvd_of_smul_eq_zero {q N : Nat} {G : α} (hq : ∀ m, m ∣ q → m = 1 ∨ m = q)
    (hG : G ≠ zero) (e : smul q G = zero) (eN : smul N G = zero) : q ∣ N := by
  rcases hq _ (Nat.gcd_dvd_left q N) with h1 | hq'
  · exact absurd (by rw [← h.smul_one G, ← h1]; exact h.smul_gcd_eq_zero q N e eN) hG
  · rw [← hq']; exact Nat.gcd_dvd_right q N

/-- **The order of `T` divides `N`**: `[k]T = O` at `k > 0` but at no `0 < n < k`. -/
theorem dvd_of_smul_ne_zero {k N : Nat} {T : α} (hk : 0 < k) (e : smul k T = zero)
    (hne : ∀ n, 0 < n → n < k → smul n T ≠ zero) (eN : smul N T = zero) : k ∣ N := by
  apply Nat.dvd_of_mod_eq_zero
  rcases Nat.eq_zero_or_pos (N % k) with h0 | h0
  · exact h0
  · exact absurd (by rw [← h.smul_mod e]; exact eN) (hne _ h0 (Nat.mod_lt N hk))

/-! ## Lagrange -/

/-- The points of `l` added up. -/
def sum (add : α → α → α) (zero : α) (l : List α) : α := l.foldr add zero

theorem sum_map_add (P : α) (l : List α) :
    sum add zero (l.map (add P)) = add (smul l.length P) (sum add zero l) := by
  induction l with
  | nil => simp only [sum, List.map_nil, List.foldr_nil, List.length_nil]; rw [h.smul_zero, h.add_zero]
  | cons Q l ih =>
    simp only [sum, List.map_cons, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, h.smul_succ, h.add_assoc, h.add_assoc, h.add_left_comm Q, h.add_left_comm P]

/-- **Lagrange**: `l` lists every point once, so `[#l]P = O`. -/
theorem smul_length_eq_zero (l : List α) (hl : l.Nodup) (hall : ∀ Q, Q ∈ l) (P : α) :
    smul l.length P = zero := by
  have hnd : (l.map (add P)).Nodup :=
    List.Pairwise.map _ (fun a b hab e => hab (h.add_left_cancel e)) hl
  have hp : List.Perm (l.map (add P)) l := by
    rw [List.perm_ext_iff_of_nodup hnd hl]
    intro Q
    refine ⟨fun _ => hall Q, fun _ => List.mem_map.mpr ⟨add (neg P) Q, hall _, ?_⟩⟩
    rw [← h.add_assoc, h.add_neg, h.zero_add]
  have hs : sum add zero (l.map (add P)) = sum add zero l :=
    List.Perm.foldr_eq' hp (fun x _ y _ z => by rw [← h.add_assoc, h.add_comm y x, h.add_assoc]) zero
  rw [h.sum_map_add] at hs
  apply h.add_left_cancel (P := sum add zero l)
  rw [h.add_comm, hs, h.add_zero]

end Laws

/-- **Counting points**: `l` without repeats, `f` injective with each `f P` in `m`, then
`#l ≤ #m`. -/
theorem length_le_of_injective {β : Type} (f : α → β) (hf : ∀ P Q, f P = f Q → P = Q)
    (l : List α) (hl : l.Nodup) (m : List β) (hm : ∀ P, f P ∈ m) : l.length ≤ m.length := by
  rw [← List.length_map (f := f)]
  exact List.Nodup.length_le_of_subset (List.Pairwise.map _ (fun a b hab e => hab (hf a b e)) hl)
    (fun b hb => by obtain ⟨P, -, rfl⟩ := List.mem_map.mp hb; exact hm P)

end Spec.EcGroup.Order
