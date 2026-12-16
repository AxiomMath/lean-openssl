module

/-!
# The Gregorian calendar and seconds since the epoch

Sources:
- `isLeap`: [RFC 3339 §2](https://www.rfc-editor.org/rfc/rfc3339#section-2) ("leap year"),
  [Appendix C](https://www.rfc-editor.org/rfc/rfc3339#appendix-C)
- `daysInMonth`: [RFC 3339 §5.7](https://www.rfc-editor.org/rfc/rfc3339#section-5.7)
- `daysFromCivil`, `DateTime.seconds`:
  [POSIX.1-2024 XBD §4.19](https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap04.html#tag_04_19)
  (written for the years from 1970)
- `DateTime.ofSeconds`:
  [POSIX.1-2024 `gmtime`](https://pubs.opengroup.org/onlinepubs/9799919799/functions/gmtime.html)

RFC 3339 is written for the years 0000 to 9999. The definitions here apply the same rules to
every integer year (the proleptic calendar, in which year 0 is a leap year).
-/

namespace Spec.Calendar

def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- The days of month `m` (1 = January, …, 12 = December) of year `y`. -/
public def daysInMonth (y : Int) : Nat → Nat
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

@[expose] public def ValidDate (y : Int) (m d : Nat) : Prop :=
  1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m

public instance (y : Int) (m d : Nat) : Decidable (ValidDate y m d) := by
  unfold ValidDate; infer_instance

/-- The days of the months of year `y` before month `m`. -/
def daysBeforeMonth (y : Int) (m : Nat) : Nat :=
  ((List.range (m - 1)).map (fun i => daysInMonth y (i + 1))).sum

/-- The leap years before year `y`, counted from an origin that cancels in the difference of two
values, with `/` on `Int` rounding down. -/
def leapYearsBefore (y : Int) : Int := (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400

/-- The days of the years from 1970 up to `y` (negative before 1970). -/
def daysBeforeYear (y : Int) : Int :=
  365 * (y - 1970) + (leapYearsBefore y - leapYearsBefore 1970)

/-- The day number of a date: the days since 1970-01-01. -/
public def daysFromCivil (y : Int) (m d : Nat) : Int :=
  daysBeforeYear y + (daysBeforeMonth y m : Int) + (d : Int) - 1

/-- The year of day number `z`: a year has 365.2425 days on average, so the estimate `e` is at
most one year away. -/
def yearOf (z : Int) : Int :=
  let e := 1970 + z * 400 / (400 * 365 + 97)
  if daysBeforeYear (e + 1) ≤ z then e + 1
  else if daysBeforeYear e ≤ z then e
  else e - 1

/-- The month of day `r` of year `y` (`r = 0` is January 1): the number of months that have
begun by then. -/
def monthOf (y : Int) (r : Nat) : Nat :=
  (List.range 12).countP (fun i => daysBeforeMonth y (i + 1) ≤ r)

/-- The date of day number `z`: its year, its month in that year, and its day in that month. -/
public def civilFromDays (z : Int) : Int × Nat × Nat :=
  let y := yearOf z
  let r := (z - daysBeforeYear y).toNat
  let m := monthOf y r
  (y, m, r - daysBeforeMonth y m + 1)

/-- A date and a time of day in UTC: POSIX's broken-down time with the year and the month as
written (`tm_year + 1900`, `tm_mon + 1`). -/
public structure DateTime where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  deriving Repr, @[expose] DecidableEq, Inhabited

/-- There is no second 60: in seconds since the epoch, every day has 86400 seconds. -/
@[expose] public def DateTime.Valid (t : DateTime) : Prop :=
  ValidDate t.year t.month t.day ∧ t.hour ≤ 23 ∧ t.minute ≤ 59 ∧ t.second ≤ 59

public instance (t : DateTime) : Decidable t.Valid := by unfold DateTime.Valid; infer_instance

/-- The seconds since 1970-01-01T00:00:00Z. -/
public def DateTime.seconds (t : DateTime) : Int :=
  daysFromCivil t.year t.month t.day * 86400 +
    ((t.hour * 3600 + t.minute * 60 + t.second : Nat) : Int)

/-- The date and time of `seconds` seconds since 1970-01-01T00:00:00Z. -/
public def DateTime.ofSeconds (seconds : Int) : DateTime :=
  let date := civilFromDays (seconds / 86400)
  let time := (seconds % 86400).toNat
  ⟨date.1, date.2.1, date.2.2, time / 3600, time / 60 % 60, time % 60⟩

end Spec.Calendar
