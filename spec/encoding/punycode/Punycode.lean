module

/-!
# Punycode decoding

Sources: [RFC 3492](https://www.rfc-editor.org/rfc/rfc3492):
- `base` … `initialN`: the parameter values of
  [§5](https://www.rfc-editor.org/rfc/rfc3492#section-5)
- `digitValue`: §5, the digit-values of the basic code points
- `adaptLoop`, `adapt`: [§6.1](https://www.rfc-editor.org/rfc/rfc3492#section-6.1)
- `decodeDeltas`, `decode`: [§6.2](https://www.rfc-editor.org/rfc/rfc3492#section-6.2), with the
  overflow handling of [§6.4](https://www.rfc-editor.org/rfc/rfc3492#section-6.4)

The input is a string of octets; an octet from 0x80 up is not a basic code point.
-/

namespace Spec.Punycode

def base : Nat := 36
def tMin : Nat := 1
def tMax : Nat := 26
def skew : Nat := 38
def damp : Nat := 700
def initialBias : Nat := 72
def initialN : Nat := 0x80

/-- The largest integer of §6.4; larger values are an overflow. -/
def maxint : Nat :=
  -- Unspecified in RFC 3492 §6.4; OpenSSL's choice.
  2 ^ 32 - 1

def digitValue (c : UInt8) : Option Nat :=
  if 0x41 ≤ c ∧ c ≤ 0x5A then some (c.toNat - 0x41)
  else if 0x61 ≤ c ∧ c ≤ 0x7A then some (c.toNat - 0x61)
  else if 0x30 ≤ c ∧ c ≤ 0x39 then some (c.toNat - 0x30 + 26)
  else none

/-- The `while` loop of `adapt`, which divides `delta` at most `fuel` times; `delta` times are
enough. -/
def adaptLoop (delta k : Nat) : (fuel : Nat) → Nat
  | fuel + 1 =>
    if delta > (base - tMin) * tMax / 2 then adaptLoop (delta / (base - tMin)) (k + base) fuel
    else k + (base - tMin + 1) * delta / (delta + skew)
  | 0 => k + (base - tMin + 1) * delta / (delta + skew)

def adapt (delta numPoints : Nat) (firstTime : Bool) : Nat :=
  let delta := if firstTime then delta / damp else delta / 2
  let delta := delta + delta / numPoints
  adaptLoop delta 0 delta

/-- The main loop of §6.2 from one digit on: `oldi`, `w` and `k` are those of the
variable-length integer being read, which starts at `oldi`; `i` is its value so far. -/
def decodeDeltas (n bias oldi i w k : Nat) (output : List Nat) : List UInt8 → Option (List Nat)
  | [] => if k = base then some output else none
  | c :: rest => do
    let digit ← digitValue c
    let i := i + digit * w
    guard (i ≤ maxint)
    let t := if k ≤ bias then tMin else if k ≥ bias + tMax then tMax else k - bias
    if digit < t then
      let bias := adapt (i - oldi) (output.length + 1) (oldi = 0)
      let n := n + i / (output.length + 1)
      guard (n ≤ maxint)
      let i := i % (output.length + 1)
      decodeDeltas n bias (i + 1) (i + 1) 1 base (output.insertIdx i n) rest
    else if w * (base - t) > maxint then none
    else decodeDeltas n bias oldi i (w * (base - t)) (k + base) output rest

/-- The code points of a Punycode string. -/
public def decode (input : List UInt8) : Option (List Nat) :=
  let delimiter : UInt8 := '-'.toUInt8
  -- The code points before the last delimiter, if there are any, are basic.
  let basicCount := match input.reverse.idxOf? delimiter with
    | some j => input.length - 1 - j
    | none => 0
  let basic := input.take basicCount
  let rest := if basicCount > 0 then input.drop (basicCount + 1) else input
  if basic.all (· < 0x80) then
    decodeDeltas initialN initialBias 0 0 1 base (basic.map (·.toNat)) rest
  else none

end Spec.Punycode
