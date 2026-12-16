module

/-!
# Ceiling division

Sources:
- `ceilDiv`: `⌈a / b⌉`, the ceiling of `a / b`. For example
  [NIST SP 800-90A Rev. 1 §5](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=18)
  (`⎡x⎤`) and
  [RFC 8018 §5.2](https://www.rfc-editor.org/rfc/rfc8018#section-5.2) (`CEIL`).
-/

namespace Spec

/-- `⌈a / b⌉` for naturals, with `b > 0`. -/
public def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

namespace Notation

/-- A sum needs parentheses: `⌈(a + b) / c⌉`. -/
scoped syntax:max (name := ceilDivNotation) "⌈" term:71 " / " term:71 "⌉" : term

scoped macro_rules (kind := ceilDivNotation)
  | `(⌈$a / $b⌉) => `(Spec.ceilDiv $a $b)

end Notation

open Notation

end Spec
