module

public import Asn1Time
public import ByteTheorems
import all Asn1Time
import all Byte
import all Calendar

/-!
# X.509 validity times: theorems and examples for `Asn1Time.lean`
-/

namespace Spec.Asn1Time

open Spec.Calendar (DateTime)
open Spec.Ascii (decimalFixedWidth readDecimalFixedWidth readDecimalFixedWidth_decimalFixedWidth)

/-! ## Theorems -/

/-- `parse` is the partial inverse of `format` on the validity times. -/
public theorem parse_eq_some_iff (ty : TimeType) (contents : List UInt8) (t : DateTime) :
    parse ty.tag contents = some t ↔ ValidTime ty t ∧ format ty t = contents := by
  have hof : TimeType.ofTag ty.tag = some ty := by cases ty <;> decide
  constructor
  · intro h
    simp only [parse, hof, bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨t', _, h⟩ := h
    split at h
    · cases h; assumption
    · cases h
  · rintro ⟨hv, rfl⟩
    have hread : readFields ty (format ty t) = some t := by
      obtain ⟨y, mo, d, h, mi, s⟩ := t
      obtain ⟨hy, ⟨_, hm, _, hd⟩, hh, hmi, hs⟩ := hv
      simp only at hy hm hd hh hmi hs
      have hd100 : d < 100 := by
        have : Calendar.daysInMonth y mo ≤ 31 := by
          unfold Calendar.daysInMonth; split <;> (try split) <;> omega
        omega
      have hmap : ∀ cs : List Char, cs.all (fun c => c.toNat < 128) = true →
          (cs.map Char.toUInt8).map Char.ofUInt8 = cs := by
        intro cs hcs
        rw [List.map_map]
        conv => rhs; rw [← List.map_id cs]
        refine List.map_congr_left fun c hc => ?_
        have hc := List.all_eq_true.1 hcs c hc
        simp only [decide_eq_true_eq] at hc
        apply Char.ext
        show c.val.toUInt8.toUInt32 = c.val
        apply UInt32.toNat_inj.1
        rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8]
        exact Nat.mod_eq_of_lt (by change c.val.toNat < 128 at hc; omega)
      have hall : ∀ w n, (decimalFixedWidth w n).all (fun c => c.toNat < 128) = true := by
        intro w n
        rw [List.all_eq_true]
        intro c hc
        have := List.all_eq_true.1 (Spec.Ascii.all_isDigit_decimalFixedWidth w n) c hc
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq,
          UInt32.le_iff_toNat_le] at this
        have : '9'.val.toNat = 57 := rfl
        simp only [decide_eq_true_eq]
        change c.val.toNat < 128
        omega
      have hchars : (format ty ⟨y, mo, d, h, mi, s⟩).map Char.ofUInt8 =
          decimalFixedWidth ty.yearDigits y.toNat ++ (decimalFixedWidth 2 mo ++
            (decimalFixedWidth 2 d ++ (decimalFixedWidth 2 h ++ (decimalFixedWidth 2 mi ++
              (decimalFixedWidth 2 s ++ ['Z']))))) := by
        rw [format, hmap]
        · simp only [List.append_assoc]
        · simp only [List.all_append, hall, List.all_cons, List.all_nil, Bool.true_and]
          decide
      unfold readFields
      rw [hchars]
      cases ty with
      | utc =>
        simp only [InYears] at hy
        have hmod : decimalFixedWidth 2 (y.toNat % 100) = decimalFixedWidth 2 y.toNat := by
          have h1 : Fin.ofNat 10 (y.toNat % 100 / 10) = Fin.ofNat 10 (y.toNat / 10) := by
            ext; simp only [Fin.val_ofNat]; omega
          have h2 : Fin.ofNat 10 (y.toNat % 100) = Fin.ofNat 10 y.toNat := by
            ext; simp only [Fin.val_ofNat]; omega
          simp only [decimalFixedWidth, h1, h2]
        have hp : ((TimeType.utc.yearOf (y.toNat % 100) : Nat) : Int) = y := by
          simp only [TimeType.yearOf, pivotYear]; split <;> omega
        simp only [TimeType.yearDigits, ← hmod, bind, Option.bind_some,
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide)
            (show y.toNat % 100 < 10 ^ 2 by omega),
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide) (show mo < 10 ^ 2 by omega),
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide) (show d < 10 ^ 2 by omega),
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide) (show h < 10 ^ 2 by omega),
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide) (show mi < 10 ^ 2 by omega),
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide) (show s < 10 ^ 2 by omega), hp]
      | generalized =>
        simp only [InYears] at hy
        have hp : ((TimeType.generalized.yearOf y.toNat : Nat) : Int) = y := by
          simp only [TimeType.yearOf]; omega
        simp only [TimeType.yearDigits, bind, Option.bind_some,
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide)
            (show y.toNat < 10 ^ 4 by omega),
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide) (show mo < 10 ^ 2 by omega),
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide) (show d < 10 ^ 2 by omega),
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide) (show h < 10 ^ 2 by omega),
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide) (show mi < 10 ^ 2 by omega),
          readDecimalFixedWidth_decimalFixedWidth _ _ _ (by decide) (show s < 10 ^ 2 by omega), hp]
    simp only [parse, hof, hread, bind, Option.bind_some, hv, true_and, ↓reduceIte]

/-! ## Examples -/

open Spec.Ascii (decimalFixedWidth readDecimalFixedWidth)

-- RFC 5280 §4.1.2.5: `99991231235959Z`, and a GeneralizedTime with a year before 2050.
example : parse tagGeneralizedTime "99991231235959Z".toUTF8.toList =
      some ⟨9999, 12, 31, 23, 59, 59⟩ ∧
    parse tagGeneralizedTime "20230815120000Z".toUTF8.toList = some ⟨2023, 8, 15, 12, 0, 0⟩ := by
  decide +kernel

-- RFC 5280 §4.1.2.5.1: `YY ≥ 50` is 19YY, `YY < 50` is 20YY.
example : pivotYear 50 = 1950 ∧ pivotYear 99 = 1999 ∧ pivotYear 0 = 2000 ∧
    pivotYear 49 = 2049 := by
  decide

example : format .utc ⟨2023, 8, 15, 12, 0, 0⟩ = "230815120000Z".toUTF8.toList ∧
    format .utc ⟨1999, 12, 31, 23, 59, 59⟩ = "991231235959Z".toUTF8.toList ∧
    format .generalized ⟨2050, 1, 1, 0, 0, 5⟩ = "20500101000005Z".toUTF8.toList := by
  decide +kernel

-- The pivot at both ends, and the epoch.
example : parse tagUtcTime "491231235959Z".toUTF8.toList = some ⟨2049, 12, 31, 23, 59, 59⟩ ∧
    parse tagUtcTime "500101000000Z".toUTF8.toList = some ⟨1950, 1, 1, 0, 0, 0⟩ ∧
    (parse tagUtcTime "700101000000Z".toUTF8.toList).map (·.seconds) = some 0 := by
  decide +kernel

-- Refused: a differential, no seconds, a fraction, no `Z`, a date that does not exist, hour 24,
-- second 60, another tag.
example : parse tagUtcTime "230815170000+0500".toUTF8.toList = none ∧
    parse tagUtcTime "2308151200Z".toUTF8.toList = none ∧
    parse tagGeneralizedTime "20500101000000.5Z".toUTF8.toList = none ∧
    parse tagGeneralizedTime "20230815120000".toUTF8.toList = none ∧
    parse tagUtcTime "230229120000Z".toUTF8.toList = none ∧
    parse tagUtcTime "230815240000Z".toUTF8.toList = none ∧
    parse tagUtcTime "230815120060Z".toUTF8.toList = none ∧
    parse 25 "230815120000Z".toUTF8.toList = none := by
  decide +kernel

end Spec.Asn1Time
