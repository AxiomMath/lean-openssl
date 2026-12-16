module

public import Calendar
public import Byte

-- `decide` in the examples unfolds `String.toUTF8`, which core does not expose to a module.
import all Init.Data.String.Defs

/-!
# X.509 validity times

Sources:
- `tagUtcTime`, `tagGeneralizedTime`:
  [X.680 (02/2021) §8, Table 1](https://www.itu.int/rec/T-REC-X.680-202102-I/en)
- `pivotYear`: the UTCTime form,
  [RFC 5280 §4.1.2.5.1](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.5.1)
- `TimeType.yearDigits`: the GeneralizedTime form,
  [RFC 5280 §4.1.2.5.2](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.5.2)
- `ValidTime`, `format`, `parse`:
  [RFC 5280 §4.1.2.5](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.5), with the DER
  rules of [X.690 (02/2021) §11.7 and §11.8](https://www.itu.int/rec/T-REC-X.690-202102-I/en)
- `instant?`: time ordering during issuer selection, which also accepts forms outside [§4.1.2.5](https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.5)
-/

namespace Spec.Asn1Time

open Spec.Calendar (DateTime)
open Spec.Ascii (decimalFixedWidth readDecimalFixedWidth)

def tagUtcTime : Nat := 23
public def tagGeneralizedTime : Nat := 24

public inductive TimeType where
  | utc
  | generalized
  deriving Repr, @[expose] DecidableEq, Inhabited

public def TimeType.tag : TimeType → Nat
  | .utc => tagUtcTime
  | .generalized => tagGeneralizedTime

/-- The type of a tag number, or `none` for any other tag. -/
public def TimeType.ofTag (tag : Nat) : Option TimeType :=
  [TimeType.utc, .generalized].find? (·.tag = tag)

/-- The digits of the year: `YY` in a UTCTime, `YYYY` in a GeneralizedTime. -/
def TimeType.yearDigits : TimeType → Nat
  | .utc => 2
  | .generalized => 4

def pivotYear (yy : Nat) : Nat := if 50 ≤ yy then 1900 + yy else 2000 + yy

/-- The year that the year digits stand for. -/
def TimeType.yearOf : TimeType → Nat → Nat
  | .utc, yy => pivotYear yy
  | .generalized, yyyy => yyyy

/-- The years a value of the type carries. -/
@[expose] public def InYears : TimeType → Int → Prop
  | .utc, y => 1950 ≤ y ∧ y ≤ 2049
  -- Unspecified in RFC 5280 §4.1.2.5, whose UTCTime rule for the years through 2049 binds CAs;
  -- OpenSSL's choice: a GeneralizedTime can also carry a year through 2049.
  | .generalized, y => 0 ≤ y ∧ y ≤ 9999

public instance (ty : TimeType) (y : Int) : Decidable (InYears ty y) := by
  cases ty <;> unfold InYears <;> infer_instance

/-- A validity time of the type, in UTC, to the second, without a leap second. -/
-- OpenSSL deviates from RFC 5280 §4.1.2.5 (X.680 §46.3): it rejects a GeneralizedTime at a leap
-- second (second 60).
@[expose] public def ValidTime (ty : TimeType) (t : DateTime) : Prop := InYears ty t.year ∧ t.Valid

public instance (ty : TimeType) (t : DateTime) : Decidable (ValidTime ty t) := by
  unfold ValidTime; infer_instance

/-- The content octets: `YYMMDDHHMMSSZ` for a UTCTime (the year mod 100) and
`YYYYMMDDHHMMSSZ` for a GeneralizedTime. -/
public def format (ty : TimeType) (t : DateTime) : List UInt8 :=
  (decimalFixedWidth ty.yearDigits t.year.toNat ++ decimalFixedWidth 2 t.month ++
    decimalFixedWidth 2 t.day ++ decimalFixedWidth 2 t.hour ++ decimalFixedWidth 2 t.minute ++
    decimalFixedWidth 2 t.second ++ ['Z']).map Char.toUInt8

/-- The digits of the fields, at their places in `format`. -/
def readFields (ty : TimeType) (contents : List UInt8) : Option DateTime := do
  let (year, r) ← readDecimalFixedWidth ty.yearDigits (contents.map Char.ofUInt8)
  let (month, r) ← readDecimalFixedWidth 2 r
  let (day, r) ← readDecimalFixedWidth 2 r
  let (hour, r) ← readDecimalFixedWidth 2 r
  let (minute, r) ← readDecimalFixedWidth 2 r
  let (second, _) ← readDecimalFixedWidth 2 r
  some ⟨ty.yearOf year, month, day, hour, minute, second⟩

/-- A validity time from its tag and its content octets: the fields, accepted only if they are a
`ValidTime` and `format` writes them as the input. -/
public def parse (tag : Nat) (contents : List UInt8) : Option DateTime := do
  let ty ← TimeType.ofTag tag
  let t ← readFields ty contents
  if ValidTime ty t ∧ format ty t = contents then some t else none

/-- The seconds that the fractional seconds of a GeneralizedTime leave: a `.`, then one digit or
more. -/
def dropFraction : List Char → Option (List Char)
  | '.' :: rest =>
    let digits := rest.takeWhile Char.isDigit
    if digits.isEmpty then none else some (rest.drop digits.length)
  | cs => some cs

/-- The zone at the end of a time: `Z`, or a differential `+hhmm` or `-hhmm` of at most 12 hours
and 59 minutes, as seconds to subtract to have UTC. -/
def readZone : List Char → Option Int
  | ['Z'] => some 0
  | sign :: rest =>
    if sign = '+' ∨ sign = '-' then do
      let (hh, r) ← readDecimalFixedWidth 2 rest
      let (mm, r) ← readDecimalFixedWidth 2 r
      if r = [] ∧ hh ≤ 12 ∧ mm ≤ 59 then
        some ((if sign = '+' then 1 else -1) * ((hh * 3600 + mm * 60 : Nat) : Int))
      else none
    else none
  | [] => none

/-- The instant of a time as OpenSSL reads it to compare two, in seconds since
1970-01-01T00:00:00Z: `YYMMDDHHMM[SS]` (UTCTime, at least 13 octets) or `YYYYMMDDHHMM[SS][.d+]`
(GeneralizedTime, at least 15), the seconds left out only right before the zone; then `readZone`;
the fields a `DateTime.Valid`; a differential that leaves 0000-01-01T00:00:00Z to
9999-12-31T23:59:59Z is not read. -/
-- Unspecified in RFC 5280 §6.1; OpenSSL's choice when ordering candidate issuers: accept time
-- formats outside §4.1.2.5. The validity-period check uses the stricter `parse` above.
public def instant? (tag : Nat) (contents : List UInt8) : Option Int := do
  let ty ← TimeType.ofTag tag
  guard (ty.yearDigits + 11 ≤ contents.length)
  let (year, r) ← readDecimalFixedWidth ty.yearDigits (contents.map Char.ofUInt8)
  let (month, r) ← readDecimalFixedWidth 2 r
  let (day, r) ← readDecimalFixedWidth 2 r
  let (hour, r) ← readDecimalFixedWidth 2 r
  let (minute, r) ← readDecimalFixedWidth 2 r
  let (second, r) ←
    if r.head? = some 'Z' ∨ r.head? = some '+' ∨ r.head? = some '-' then some (0, r)
    else readDecimalFixedWidth 2 r
  let r ← if ty = .generalized then dropFraction r else some r
  let offset ← readZone r
  let t : DateTime := ⟨ty.yearOf year, month, day, hour, minute, second⟩
  guard t.Valid
  let s := t.seconds - offset
  guard (offset = 0 ∨ (⟨0, 1, 1, 0, 0, 0⟩ : DateTime).seconds ≤ s ∧
      s ≤ (⟨9999, 12, 31, 23, 59, 59⟩ : DateTime).seconds)
  some s

end Spec.Asn1Time
