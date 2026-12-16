module

public import EcGroupCoset

@[expose] public section

/-!
# Fermat for a finite field, and the trace of `z² + z`

A field `K` listed once by `l` has `z ^ #l = z` (`pow_length_eq_self`): its nonzero elements are a
group under `·`, so Lagrange (`Laws.smul_length_eq_zero`) gives `z ^ (#l − 1) = 1`. For
`K = GF(2^m)` that is `z ^ (2^m) = z`.

In characteristic `2`, `z ↦ z²` is additive, so the trace `Tr β = β + β² + β⁴ + … + β^(2^(m−1))`
(`trace`, spec/curves/binary's `Fe.trace`: the `foldl` of `frobs`, its `squares`) of `z² + z`
telescopes to `z` squared `m` times plus `z`, which is `0` when squaring `m` times is the identity
(`trace_eq_zero_of_sq_add'`, or `trace_eq_zero_of_sq_add` from `z^(2^m) = z`): if `z² + z = β` has
a solution, then `Tr β = 0`.
-/

set_option autoImplicit false

namespace Spec.EcGroup.Trace

open Lean.Grind (Field CommRing Semiring)

variable {K : Type} [Field K]

theorem pow_add' (a : K) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero, Semiring.pow_zero, Semiring.mul_one]
  | n + 1 => by rw [← Nat.add_assoc, Semiring.pow_succ, Semiring.pow_succ, pow_add' a m n,
      Semiring.mul_assoc]

theorem pow_mul'' (a : K) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by rw [Nat.mul_succ, pow_add', pow_mul'' a m n, Semiring.pow_succ]

theorem pow_ne_zero' {a : K} (ha : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by rw [Semiring.pow_zero]; exact Field.zero_ne_one ∘ Eq.symm
  | n + 1 => by
    rw [Semiring.pow_succ]; intro h
    rcases Field.of_mul_eq_zero h with h | h
    · exact pow_ne_zero' ha n h
    · exact ha h

theorem inv_ne_zero' {a : K} (ha : a ≠ 0) : a⁻¹ ≠ 0 := fun h => by
  have := Field.mul_inv_cancel ha
  rw [h, Semiring.mul_zero] at this
  exact Field.zero_ne_one this

theorem mul_ne_zero' {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  rcases Field.of_mul_eq_zero h with h | h
  · exact ha h
  · exact hb h

/-! ## The multiplicative group -/

/-- The nonzero elements. -/
abbrev Units' (K : Type) [Field K] : Type := {a : K // a ≠ 0}

/-- `Units' K` under `·`, as `EcGroupOrder`'s `Laws` (`add` is `·`, `zero` is `1`). -/
theorem mulLaws :
    Order.Laws (fun (u v : Units' K) => ⟨u.1 * v.1, mul_ne_zero' u.2 v.2⟩)
      ⟨1, Field.zero_ne_one ∘ Eq.symm⟩ (fun u => ⟨u.1⁻¹, inv_ne_zero' u.2⟩)
      (fun n u => ⟨u.1 ^ n, pow_ne_zero' u.2 n⟩) where
  add_comm _ _ := Subtype.ext (CommRing.mul_comm _ _)
  add_assoc _ _ _ := Subtype.ext (Semiring.mul_assoc _ _ _)
  zero_add _ := Subtype.ext (Semiring.one_mul _)
  add_neg u := Subtype.ext (Field.mul_inv_cancel u.2)
  smul_zero _ := Subtype.ext (Semiring.pow_zero _)
  smul_succ _ _ := Subtype.ext (Semiring.pow_succ _ _)

variable [DecidableEq K]

theorem length_eq_one_of_all_eq {l : List K} (hl : l.Nodup) {x : K} (hx : x ∈ l)
    (hall : ∀ y ∈ l, y = x) : l.length = 1 := by
  have : List.Perm l [x] := by
    rw [List.perm_ext_iff_of_nodup hl (by simp)]
    intro y
    simp only [List.mem_singleton]
    exact ⟨hall y, fun h => h ▸ hx⟩
  rw [this.length_eq]; rfl

/-- **Fermat**: `l` lists every element of `K` once, so `z ^ #l = z`. -/
theorem pow_length_eq_self (l : List K) (hl : l.Nodup) (hall : ∀ z, z ∈ l) (z : K) :
    z ^ l.length = z := by
  let l0 := l.filter fun x => x ≠ 0
  have hsplit := Order.length_filter_add (fun x => decide (x ≠ 0)) l
  have h1 : (l.filter fun x => !decide (x ≠ 0)).length = 1 := by
    apply length_eq_one_of_all_eq (hl.filter _) (x := 0)
    · simp [List.mem_filter, hall]
    · intro y hy; simpa using (List.mem_filter.mp hy).2
  have hpos : 1 ≤ l.length := by omega
  by_cases hz : z = 0
  · subst hz
    obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
    rw [hn, Semiring.pow_succ, Semiring.mul_zero]
  · let L : List (Units' K) := l0.pmap Subtype.mk (fun x hx => by
      simpa using (List.mem_filter.mp hx).2)
    have hL : L.Nodup :=
      List.Pairwise.pmap (hl.filter _) _ (fun _ _ _ _ hxy e => hxy (congrArg Subtype.val e))
    have hLall : ∀ u, u ∈ L := fun u => List.mem_pmap.mpr
      ⟨u.1, List.mem_filter.mpr ⟨hall _, by simpa using u.2⟩, rfl⟩
    have e := congrArg Subtype.val (mulLaws.smul_length_eq_zero L hL hLall ⟨z, hz⟩)
    simp only [L, List.length_pmap] at e
    have : l.length = l0.length + 1 := by simp only [l0]; omega
    rw [this, Semiring.pow_succ, e, Semiring.one_mul]

/-! ## The trace in characteristic `2` -/

/-- `a, a², a⁴, …, a^(2^(k−1))`, as spec/curves/binary's `squares`. -/
def frobs : Nat → K → List K
  | 0, _ => []
  | k + 1, a => a :: frobs k (a * a)

/-- `Tr β = β + β² + … + β^(2^(m−1))`, as spec/curves/binary's `trace`. -/
def trace (m : Nat) (β : K) : K := (frobs m β).foldl (· + ·) 0

theorem foldl_add (l : List K) (a : K) : l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
  induction l generalizing a with
  | nil => simp only [List.foldl_nil]; grind
  | cons b l ih => simp only [List.foldl_cons]; rw [ih, ih (0 + b)]; grind

theorem trace_succ (m : Nat) (β : K) : trace (m + 1) β = β + trace m (β * β) := by
  simp only [trace, frobs, List.foldl_cons]; rw [foldl_add]; grind

/-- `f` applied `n + 1` times, the first time innermost. -/
theorem repeat_succ' {β : Type} (f : β → β) : ∀ (n : Nat) (a : β),
    Nat.repeat f (n + 1) a = Nat.repeat f n (f a)
  | 0, _ => rfl
  | n + 1, a => by
    show f (Nat.repeat f (n + 1) a) = f (Nat.repeat f n (f a))
    rw [repeat_succ' f n a]

/-- `z` squared `k` times is `z^(2^k)`. -/
theorem repeat_sq (z : K) : ∀ k : Nat, Nat.repeat (fun z : K => z * z) k z = z ^ (2 ^ k)
  | 0 => by
    show z = z ^ (2 ^ 0)
    rw [Nat.pow_zero, Semiring.pow_one]
  | k + 1 => by
    show Nat.repeat (fun z : K => z * z) k z * Nat.repeat (fun z : K => z * z) k z = _
    rw [repeat_sq z k, Nat.pow_succ, pow_mul'', Semiring.pow_two]

variable [Lean.Grind.IsCharP K 2]

/-- The trace of `z² + z` telescopes. -/
theorem trace_sq_add : ∀ (m : Nat) (z : K), trace m (z * z + z) = Nat.repeat (fun z : K => z * z) m z + z
  | 0, z => by simp only [trace, frobs, List.foldl_nil]; show (0 : K) = z + z; grind
  | m + 1, z => by
    rw [trace_succ, show (z * z + z) * (z * z + z) = (z * z) * (z * z) + z * z by grind,
      trace_sq_add m (z * z), repeat_succ']
    grind

/-- **The trace criterion**: if `z² + z = β` and squaring `m` times is the identity
(`K = GF(2^m)`), then `Tr β = 0`. -/
theorem trace_eq_zero_of_sq_add' (m : Nat) (hfrob : ∀ z : K, Nat.repeat (fun z : K => z * z) m z = z)
    {z β : K} (h : z * z + z = β) : trace m β = 0 := by
  rw [← h, trace_sq_add, hfrob]; grind

/-- **The trace criterion**, with Frobenius as `z^(2^m) = z` (`pow_length_eq_self`). -/
theorem trace_eq_zero_of_sq_add (m : Nat) (hfrob : ∀ z : K, z ^ (2 ^ m) = z) {z β : K}
    (h : z * z + z = β) : trace m β = 0 :=
  trace_eq_zero_of_sq_add' m (fun z => by rw [repeat_sq, hfrob]) h

end Spec.EcGroup.Trace
