module

public import Calendar
import all Calendar

/-!
# The Gregorian calendar: theorems and examples for `Calendar.lean`
-/

namespace Spec.Calendar

/-! ## Theorems -/

/-- `civilFromDays` is the inverse of `daysFromCivil` on the valid dates. -/
public theorem civilFromDays_eq_iff (z y : Int) (m d : Nat) :
    civilFromDays z = (y, m, d) ↔ ValidDate y m d ∧ daysFromCivil y m d = z := by
  have hsucc : ∀ y, daysBeforeYear (y + 1) = daysBeforeYear y + if isLeap y then 366 else 365 := by
    intro y
    unfold daysBeforeYear leapYearsBefore isLeap
    split <;> simp_all <;> omega
  have hyear : ∀ z, daysBeforeYear (yearOf z) ≤ z ∧ z < daysBeforeYear (yearOf z + 1) := by
    intro z
    have w : daysBeforeYear (1970 + z * 400 / (400 * 365 + 97) - 1) ≤ z ∧
        z < daysBeforeYear (1970 + z * 400 / (400 * 365 + 97) + 2) := by
      unfold daysBeforeYear leapYearsBefore
      omega
    simp only [yearOf]
    generalize 1970 + z * 400 / (400 * 365 + 97) = e at w
    split
    · exact ⟨by assumption, by rw [show e + 1 + 1 = e + 2 by omega]; exact w.2⟩
    · split
      · exact ⟨by assumption, by omega⟩
      · exact ⟨w.1, by rw [Int.sub_add_cancel]; omega⟩
  -- The month arithmetic depends on the year only through `isLeap`, so a leap year (0) and a
  -- common year (1) stand for all.
  have hmonth : ∀ y, ∃ y' ∈ [(0 : Int), 1], isLeap y' = isLeap y ∧
      (∀ m, daysBeforeMonth y m = daysBeforeMonth y' m) ∧
      (∀ m, daysInMonth y m = daysInMonth y' m) ∧ (∀ r, monthOf y r = monthOf y' r) := by
    intro y
    obtain ⟨y', hy', hl⟩ : ∃ y' ∈ [(0 : Int), 1], isLeap y = isLeap y' := by
      cases hl : isLeap y
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨0, by simp, by decide⟩
    have e : ∀ m, daysInMonth y m = daysInMonth y' m := by
      intro m; unfold daysInMonth; split <;> simp only [hl]
    have hb : ∀ m, daysBeforeMonth y m = daysBeforeMonth y' m := by
      intro m; simp only [daysBeforeMonth, e]
    exact ⟨y', hy', hl.symm, hb, e, fun r => by simp only [monthOf, hb]⟩
  constructor
  · intro h
    obtain ⟨s₁, s₂⟩ := hyear z
    have hs := hsucc (yearOf z)
    simp only [civilFromDays, Prod.mk.injEq] at h
    obtain ⟨hy, hm, hd⟩ := h
    generalize yearOf z = Y at s₁ s₂ hs hy hm hd
    subst hy
    obtain ⟨y', hy', hl, hb, he, hmo⟩ := hmonth Y
    have key : ∀ y' ∈ [(0 : Int), 1], ∀ r : Fin 366, r.val < (if isLeap y' then 366 else 365) →
        1 ≤ monthOf y' r ∧ monthOf y' r ≤ 12 ∧ daysBeforeMonth y' (monthOf y' r) ≤ r ∧
          r < daysBeforeMonth y' (monthOf y' r) + daysInMonth y' (monthOf y' r) := by
      decide +kernel
    generalize hr : (z - daysBeforeYear Y).toNat = r at hm hd
    have hr' : r < if isLeap y' then 366 else 365 := by
      rw [hl]; cases hL : isLeap Y <;> simp only [hL] at hs ⊢ <;> simp at hs ⊢ <;> omega
    have hr366 : r < 366 := by split at hr' <;> omega
    obtain ⟨m1, m12, mb, ml⟩ := key y' hy' ⟨r, hr366⟩ hr'
    simp only [← hmo, ← hb, ← he] at m1 m12 mb ml
    rw [hm] at m1 m12 mb ml
    subst hm
    refine ⟨⟨m1, m12, by omega, by omega⟩, ?_⟩
    simp only [daysFromCivil]
    omega
  · rintro ⟨hv, rfl⟩
    obtain ⟨y', hy', hl, hb, he, hmo⟩ := hmonth y
    have key : ∀ y' ∈ [(0 : Int), 1], ∀ m : Fin 13, ∀ d : Fin 32, ValidDate y' m d →
        daysBeforeMonth y' m + d - 1 < (if isLeap y' then 366 else 365) ∧
          monthOf y' (daysBeforeMonth y' m + d - 1) = m := by
      decide +kernel
    have hv' : ValidDate y' m d := by
      obtain ⟨h1, h2, h3, h4⟩ := hv; exact ⟨h1, h2, h3, he m ▸ h4⟩
    have hd31 : d < 32 := by
      have : daysInMonth y m ≤ 31 := by unfold daysInMonth; split <;> (try split) <;> omega
      have := hv.2.2.2; omega
    obtain ⟨hlt, hmof⟩ := key y' hy' ⟨m, by have := hv.2.1; omega⟩ ⟨d, hd31⟩ hv'
    simp only [← hb, ← hmo, hl] at hlt hmof
    have hd1 := hv.2.2.1
    have hlt' : ((daysBeforeMonth y m + d - 1 : Nat) : Int) <
        daysBeforeYear (y + 1) - daysBeforeYear y := by
      rw [hsucc y]; cases hL : isLeap y <;> simp only [hL] at hlt ⊢ <;> simp at hlt ⊢ <;> omega
    have mono : ∀ a b : Int, a ≤ b → daysBeforeYear a ≤ daysBeforeYear b := by
      intro a b h; unfold daysBeforeYear leapYearsBefore; omega
    have hy : yearOf (daysFromCivil y m d) = y := by
      obtain ⟨s₁, s₂⟩ := hyear (daysFromCivil y m d)
      rcases Int.lt_trichotomy (yearOf (daysFromCivil y m d)) y with h | h | h
      · have := mono _ _ (show yearOf (daysFromCivil y m d) + 1 ≤ y by omega)
        unfold daysFromCivil at *; omega
      · exact h
      · have := mono _ _ (show y + 1 ≤ yearOf (daysFromCivil y m d) by omega)
        unfold daysFromCivil at *; omega
    have hr : (daysFromCivil y m d - daysBeforeYear y).toNat = daysBeforeMonth y m + d - 1 := by
      unfold daysFromCivil; omega
    simp only [civilFromDays, hy, hr, hmof, Prod.mk.injEq, true_and]
    omega

/-- `DateTime.ofSeconds` is the inverse of `DateTime.seconds` on the valid date-times. -/
public theorem ofSeconds_eq_iff (t : Int) (dt : DateTime) :
    DateTime.ofSeconds t = dt ↔ dt.Valid ∧ dt.seconds = t := by
  obtain ⟨y, m, d, h, mi, s⟩ := dt
  simp only [DateTime.ofSeconds, DateTime.Valid, DateTime.seconds, DateTime.mk.injEq]
  constructor
  · rintro ⟨hy, hm, hd, hh, hmi, hs⟩
    have hc := (civilFromDays_eq_iff (t / 86400) y m d).1 (by
      rw [← hy, ← hm, ← hd])
    obtain ⟨hv, he⟩ := hc
    refine ⟨⟨hv, by omega, by omega, by omega⟩, ?_⟩
    rw [he]
    omega
  · rintro ⟨⟨hv, hh, hmi, hs⟩, rfl⟩
    have h1 : (daysFromCivil y m d * 86400 + ((h * 3600 + mi * 60 + s : Nat) : Int)) / 86400 =
        daysFromCivil y m d := by
      omega
    have h2 : ((daysFromCivil y m d * 86400 + ((h * 3600 + mi * 60 + s : Nat) : Int)) %
        86400).toNat = h * 3600 + mi * 60 + s := by
      omega
    rw [h1, h2, (civilFromDays_eq_iff _ y m d).2 ⟨hv, rfl⟩]
    simp only [true_and]
    omega

/-! ## Examples -/

-- RFC 3339 §2: a centennial year is a leap year only if 400 divides it.
example : isLeap 2024 ∧ ¬ isLeap 2023 ∧ ¬ isLeap 1900 ∧ isLeap 2000 ∧ isLeap 0 := by decide

-- RFC 3339 §5.7: February has 29 days in a leap year only.
example : ValidDate 2024 2 29 ∧ ¬ ValidDate 2023 2 29 ∧ ¬ ValidDate 1900 2 29 ∧
    ValidDate 2000 2 29 ∧ ¬ ValidDate 2023 4 31 ∧ ¬ ValidDate 2023 13 1 ∧
    ¬ ValidDate 2023 1 0 := by
  decide

-- POSIX's expression at 2024-02-29T12:34:56Z (`tm_year = 124`, `tm_yday = 59`), whose `/`
-- truncates like `Int`'s `/` on these positive values.
example : (⟨2024, 2, 29, 12, 34, 56⟩ : DateTime).seconds =
    56 + 34 * 60 + 12 * 3600 + 59 * 86400 + (124 - 70) * 31536000 + ((124 - 69) / 4) * 86400 -
      ((124 - 1) / 100) * 86400 + ((124 + 299) / 400) * 86400 := by
  decide

-- POSIX's expression on January 1 of each year from 1970 to 2399 (`tm_yday = 0`).
example : ∀ k : Fin 430, let tmYear : Int := 70 + k
    (⟨1900 + tmYear, 1, 1, 0, 0, 0⟩ : DateTime).seconds = (tmYear - 70) * 31536000 +
      ((tmYear - 69) / 4) * 86400 - ((tmYear - 1) / 100) * 86400 +
      ((tmYear + 299) / 400) * 86400 := by
  decide +kernel

-- Day 0, the day before, and RFC 3339 §5.8's first date.
example : daysFromCivil 1970 1 1 = 0 ∧ civilFromDays 0 = (1970, 1, 1) ∧
    civilFromDays (-1) = (1969, 12, 31) ∧ daysFromCivil 1985 4 12 = 5580 ∧
    civilFromDays 5580 = (1985, 4, 12) := by
  decide

-- A leap day, and the first and last days of the years 0000 to 9999.
example : daysFromCivil 2024 2 29 = 19782 ∧ civilFromDays 19782 = (2024, 2, 29) ∧
    daysFromCivil 0 1 1 = -719528 ∧ civilFromDays (-719528) = (0, 1, 1) ∧
    daysFromCivil 9999 12 31 = 2932896 ∧ civilFromDays 2932896 = (9999, 12, 31) := by
  decide

-- Seconds and back: the epoch, one second before it, and a leap day.
example : DateTime.ofSeconds 0 = ⟨1970, 1, 1, 0, 0, 0⟩ ∧
    DateTime.ofSeconds (-1) = ⟨1969, 12, 31, 23, 59, 59⟩ ∧
    (⟨2024, 2, 29, 12, 0, 0⟩ : DateTime).seconds = 1709208000 ∧
    DateTime.ofSeconds 1709208000 = ⟨2024, 2, 29, 12, 0, 0⟩ := by
  decide

end Spec.Calendar
