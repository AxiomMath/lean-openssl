module

public import Byte
import all Byte

/-!
# ASCII characters and bytes: theorems and examples for `Byte.lean`
-/

namespace Spec.Byte

/-! ## Theorems -/

/-- A `Bool` property that holds on `allBytes` holds for every byte. -/
public theorem of_all_bytes {p : UInt8 → Bool} (h : allBytes.all p = true) (b : UInt8) :
    p b = true :=
  List.all_eq_true.1 h b
    (List.mem_map.2 ⟨b.toNat, List.mem_range.2 b.toNat_lt_size, UInt8.ofNat_toNat⟩)

end Spec.Byte

namespace Spec.Ascii

/-- `readDecimalFixedWidth` reads back what `decimalFixedWidth` writes, for `w ≥ 1` digits. -/
public theorem readDecimalFixedWidth_decimalFixedWidth (w n : Nat) (rest : List Char) (hw : 0 < w)
    (h : n < 10 ^ w) :
    readDecimalFixedWidth w (decimalFixedWidth w n ++ rest) = some (n, rest) := by
  have hd : ∀ k : Fin 10, decimalDigitVal (decimalDigits[k]'k.isLt) = some k := by decide
  have hdigits : ∀ w n, ∃ ds : List (Fin 10),
      (decimalFixedWidth w n).mapM decimalDigitVal = some ds
        ∧ ds.foldl (fun v d => 10 * v + d.val) 0 = n % 10 ^ w := by
    intro w
    induction w with
    | zero => intro n; exact ⟨[], rfl, by simp [Nat.mod_one]⟩
    | succ w ih =>
      intro n
      obtain ⟨ds, hds, hv⟩ := ih (n / 10)
      refine ⟨ds ++ [Fin.ofNat 10 n], ?_, ?_⟩
      · rw [decimalFixedWidth, List.mapM_append, hds, List.mapM_cons, hd, List.mapM_nil]; rfl
      · rw [List.foldl_append, hv]
        simp only [List.foldl_cons, List.foldl_nil, Fin.val_ofNat]
        rw [Nat.pow_succ', Nat.mod_mul]
        omega
  obtain ⟨ds, hds, hv⟩ := hdigits w n
  have hl : (decimalFixedWidth w n).length = w := by
    have hlen : ∀ w n, (decimalFixedWidth w n).length = w := by
      intro w
      induction w with
      | zero => intro n; rfl
      | succ w ih => intro n; simp [decimalFixedWidth, ih]
    exact hlen w n
  have ht : (decimalFixedWidth w n ++ rest).take w = decimalFixedWidth w n := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : (decimalFixedWidth w n ++ rest).drop w = rest := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  have hne : decimalFixedWidth w n ≠ [] := by
    intro h0; rw [h0, List.length_nil] at hl; omega
  simp [readDecimalFixedWidth, hl, ht, hdrop, decimalVal, hne, hds, hv,
    Nat.mod_eq_of_lt h]

/-- `decimalFixedWidth` writes decimal digits only. -/
public theorem all_isDigit_decimalFixedWidth (w n : Nat) :
    (decimalFixedWidth w n).all Char.isDigit = true := by
  have hd : ∀ k : Fin 10, (decimalDigits[k]'k.isLt).isDigit = true := by decide
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    simp only [decimalFixedWidth, List.all_append, ih, List.all_cons, List.all_nil,
      Bool.and_true, Bool.true_and]
    exact hd _

end Spec.Ascii

/-! ## Examples -/

namespace Spec.Byte

open Spec.Ascii

-- Each class in full.
example : allBytes.filter isAsciiAlpha =
      "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz".toUTF8.toList
    ∧ allBytes.filter isAsciiDigit = "0123456789".toUTF8.toList
    ∧ allBytes.filter isAsciiAlphaNum =
      "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz".toUTF8.toList := by
  decide +kernel

-- RFC 4343 §3: only `A`-`Z` are folded.
example : "WWW.Example-09_@[`{".toUTF8.toList.map asciiCaseFoldLower =
      "www.example-09_@[`{".toUTF8.toList
    ∧ asciiCaseFoldLower 0xC4 = 0xC4 := by decide +kernel

example : decimalVal "2026".toUTF8.toList = some 2026 ∧ Ascii.decimalVal "0085".toList = some 85
    ∧ Ascii.decimalVal [] = none ∧ Ascii.decimalVal "8a".toList = none := by decide +kernel

example : decimalFixedWidth 4 85 = "0085".toList
    ∧ readDecimalFixedWidth 2 "08Z".toList = some (8, ['Z'])
    ∧ readDecimalFixedWidth 2 "8Z".toList = none ∧ readDecimalFixedWidth 0 "08".toList = none := by
  decide +kernel

end Spec.Byte
