module

@[expose] public section

/-!
# Double-and-add

A specification can define `kP` as `addTimes` and run its examples with `doubleAndAdd`.
-/

set_option autoImplicit false

namespace Spec.EcGroup

variable {α : Type} [Add α] [Zero α]

/-- `P` added to `0` `k` times. -/
def addTimes : Nat → α → α
  | 0, _ => 0
  | k + 1, P => addTimes k P + P

/-- `kP = ⌊k/2⌋(P + P) + (k mod 2)P`. -/
def doubleAndAdd (k : Nat) (P : α) : α :=
  if k = 0 then 0
  else if k % 2 = 1 then doubleAndAdd (k / 2) (P + P) + P
  else doubleAndAdd (k / 2) (P + P)
termination_by k
decreasing_by all_goals omega

/-- Double-and-add adds `P` `k` times, on a set `S` where `+` is associative. -/
theorem doubleAndAdd_eq_addTimes (S : α → Prop) (zero_mem : S 0)
    (add_mem : ∀ x y, S x → S y → S (x + y))
    (add_assoc : ∀ x y z, S x → S y → S z → x + y + z = x + (y + z)) :
    ∀ (k : Nat) {P : α}, S P → doubleAndAdd k P = addTimes k P := by
  have mem : ∀ (k : Nat) {P : α}, S P → S (addTimes k P) := by
    intro k P hP
    induction k with
    | zero => exact zero_mem
    | succ k ih => exact add_mem _ _ ih hP
  have twice : ∀ (m : Nat) {P : α}, S P → addTimes m (P + P) = addTimes (2 * m) P := by
    intro m P hP
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
      simp only [addTimes]
      rw [ih, add_assoc _ _ _ (mem _ hP) hP hP]
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro P hP
    rw [doubleAndAdd]
    by_cases hk : k = 0
    · subst hk; rfl
    simp only [hk, ↓reduceIte]
    rw [ih (k / 2) (by omega) (add_mem _ _ hP hP), twice _ hP]
    by_cases hodd : k % 2 = 1
    · simp only [hodd, ↓reduceIte]
      rw [show k = 2 * (k / 2) + 1 by omega]
      simp only [addTimes]
      rw [show (2 * (k / 2) + 1) / 2 = k / 2 by omega]
    · simp only [hodd, ↓reduceIte]
      rw [show 2 * (k / 2) = k by omega]

end Spec.EcGroup
