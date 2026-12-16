module

-- The examples use `"…".toUTF8.toList`, whose core definitions a module does not see otherwise.
import all Init.Data.String.Defs

/-!
# ASCII characters and bytes

Sources:
- `isAsciiAlpha`, `isAsciiDigit`, `isAsciiAlphaNum`, `dot`: US-ASCII, [RFC 20](https://www.rfc-editor.org/rfc/rfc20)
- `asciiCaseFoldLower`: [RFC 4343 §3](https://www.rfc-editor.org/rfc/rfc4343#section-3)
- `decimalFixedWidth`: fields of a fixed number of digits, such as `4DIGIT` in
  [RFC 3339 §5.6](https://www.rfc-editor.org/rfc/rfc3339#section-5.6)

A byte is read as the character with the same code (`Char.ofUInt8`). A byte above `0x7F` is in
no class, has no digit value, and case folding leaves it unchanged.
-/

namespace Spec.Ascii

/-- The ten decimal digits, value 0 first. -/
def decimalDigits : Vector Char 10 := #v['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

/-- The value of a decimal digit; `none` for any other character. -/
def decimalDigitVal (c : Char) : Option (Fin 10) :=
  (List.finRange 10).find? fun v => decimalDigits[v] == c

/-- The value of a non-empty string of decimal digits, most significant first. -/
def decimalVal (cs : List Char) : Option Nat :=
  if cs = [] then none
  else (cs.mapM decimalDigitVal).map fun ds => ds.foldl (fun n d => 10 * n + d.val) 0

/-- The `w` low decimal digits of `n`, most significant first. -/
public def decimalFixedWidth : Nat → Nat → List Char
  | 0, _ => []
  | w + 1, n => decimalFixedWidth w (n / 10) ++ [decimalDigits[Fin.ofNat 10 n]]

/-- The value of the `w` decimal digits at the front of `cs`, and the rest of `cs`. -/
public def readDecimalFixedWidth (w : Nat) (cs : List Char) : Option (Nat × List Char) :=
  if w ≤ cs.length then
    (decimalVal (cs.take w)).map fun v => (v, cs.drop w)
  else none

end Spec.Ascii

namespace Spec.Byte

/-- Every byte, in order. -/
public def allBytes : List UInt8 := (List.range UInt8.size).map UInt8.ofNat

/-- An ASCII letter (core's `Char.isAlpha`). -/
public def isAsciiAlpha (b : UInt8) : Bool := (Char.ofUInt8 b).isAlpha

/-- An ASCII decimal digit (core's `Char.isDigit`). -/
public def isAsciiDigit (b : UInt8) : Bool := (Char.ofUInt8 b).isDigit

/-- An ASCII letter or decimal digit (core's `Char.isAlphanum`). -/
public def isAsciiAlphaNum (b : UInt8) : Bool := (Char.ofUInt8 b).isAlphanum

/-- An upper-case ASCII letter as its lower-case letter; every other byte unchanged (core's
`Char.toLower`). -/
public def asciiCaseFoldLower (b : UInt8) : UInt8 := (Char.ofUInt8 b).toLower.toUInt8

/-- The full stop, which separates the labels of a domain name. -/
public def dot : UInt8 := '.'.toUInt8

public def decimalVal (bs : List UInt8) : Option Nat := Ascii.decimalVal (bs.map Char.ofUInt8)

end Spec.Byte

