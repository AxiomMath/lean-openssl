module

-- `decide` in the examples unfolds `String.toUTF8`, which core does not expose to a module.
import all Init.Data.String.Defs
public import Punycode
import all Punycode

/-!
# Punycode decoding: examples for `Punycode.lean`

Sources of the examples: the sample strings of
[RFC 3492 §7.1](https://www.rfc-editor.org/rfc/rfc3492#section-7.1).
-/

namespace Spec.Punycode

/-! ## Examples -/

-- §7.1 (B) Chinese (simplified), (L) 3<nen>B<gumi><kinpachi><sensei>, (S) -> $1.00 <-.
example :
    decode "ihqwcrb4cv8a8dqg056pqjye".toUTF8.toList = some ("他们为什么不说中文".toList.map (·.toNat)) ∧
      decode "3B-ww4c5e180e575a65lsy2b".toUTF8.toList =
        some ("3年B組金八先生".toList.map (·.toNat)) ∧
      decode "-> $1.00 <--".toUTF8.toList = some ("-> $1.00 <-".toList.map (·.toNat)) := by
  decide +kernel

-- A delimiter at the start is not one, a digit sequence must end, and values above `maxint`
-- overflow.
example :
    decode "bcher-kva".toUTF8.toList = some ("bücher".toList.map (·.toNat)) ∧
      decode "-a".toUTF8.toList = none ∧ decode "9".toUTF8.toList = none ∧
      decode "99999999999".toUTF8.toList = none := by
  decide +kernel

end Spec.Punycode
