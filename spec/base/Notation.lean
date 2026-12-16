module

/-!
# The standards' notation for operations on words

Sources:
- `RotateRight`, `RotateLeft`: `⊕`, `SHR^n`, `ROTR^n` and `ROTL^n` in
  [FIPS 180-4 §3.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=13)
- File: `‖`: concatenation, for example `||` in
  [RFC 8017 §2](https://www.rfc-editor.org/rfc/rfc8017#section-2)
- File: `x ⋙ n`: `x >>> n` of [RFC 7693 §2.3](https://www.rfc-editor.org/rfc/rfc7693#section-2.3)
- File: `u ⋘ c`: `u <<< c` of D. J. Bernstein,
  [The Salsa20 specification](https://cr.yp.to/snuffle/spec.pdf)
  [§2](https://cr.yp.to/snuffle/spec.pdf#page=1)
- File: `v += u`, `v ⊕= u`, `v ⋘= c` in `do` blocks: the updates of J.-P. Aumasson and D. J. Bernstein,
  [SipHash: a fast short-input PRF](https://cr.yp.to/siphash/siphash-20120918.pdf)
  [§2](https://cr.yp.to/siphash/siphash-20120918.pdf#page=4)

Core's `>>>` and `<<<` are shifts, so the rotations are `⋙` and `⋘`. The word `⊕` has the
precedence of core's sum type `α ⊕ β`, so an equation needs parentheses: `(x ⊕ y) = z`.
-/

namespace Spec.Word

/-- `ROTR^n` on `w`-bit words, for `0 ≤ n < w`. -/
public class RotateRight (α : Type) (w : outParam Nat) where
  rotateRight : Fin w → α → α

/-- `ROTL^n` on `w`-bit words, for `0 ≤ n < w`. -/
public class RotateLeft (α : Type) (w : outParam Nat) where
  rotateLeft : Fin w → α → α

public instance : RotateRight UInt32 32 where
  rotateRight n x := (x >>> n.val.toUInt32) ||| (x <<< (32 - n.val).toUInt32)

public instance : RotateRight UInt64 64 where
  rotateRight n x := (x >>> n.val.toUInt64) ||| (x <<< (64 - n.val).toUInt64)

public instance : RotateLeft UInt32 32 where
  rotateLeft n x := (x <<< n.val.toUInt32) ||| (x >>> (32 - n.val).toUInt32)

public instance : RotateLeft UInt64 64 where
  rotateLeft n x := (x <<< n.val.toUInt64) ||| (x >>> (64 - n.val).toUInt64)

end Spec.Word

namespace Spec.Notation

/-- `x ⊕ y`: core's `x ^^^ y`. -/
scoped syntax:30 (name := xorOplus) term:31 " ⊕ " term:30 : term

scoped macro_rules (kind := xorOplus)
  | `($a ⊕ $b) => `(binop% HXor.hXor $a $b)

/-- `SHR^n x`: core's `x >>> n`. -/
scoped syntax:max (name := shiftRightWord) "SHR^" noWs term:max ppSpace term:max : term

scoped macro_rules (kind := shiftRightWord)
  | `(SHR^$n $x) => `($x >>> $n)

scoped syntax:max (name := rotateRightWord) "ROTR^" noWs term:max ppSpace term:max : term

scoped macro_rules (kind := rotateRightWord)
  | `(ROTR^$n $x) => `(Spec.Word.RotateRight.rotateRight $n $x)

scoped syntax:max (name := rotateLeftWord) "ROTL^" noWs term:max ppSpace term:max : term

scoped macro_rules (kind := rotateLeftWord)
  | `(ROTL^$n $x) => `(Spec.Word.RotateLeft.rotateLeft $n $x)

/-- `x ⋙ n`: `ROTR^n x`, with the precedence of core's `>>>`. -/
scoped syntax:75 (name := rotateRightInfix) term:75 " ⋙ " term:76 : term

scoped macro_rules (kind := rotateRightInfix)
  | `($x ⋙ $n) => `(Spec.Word.RotateRight.rotateRight $n $x)

/-- `u ⋘ c`: `ROTL^c u`, with the precedence of core's `<<<`. -/
scoped syntax:75 (name := rotateLeftInfix) term:75 " ⋘ " term:76 : term

scoped macro_rules (kind := rotateLeftInfix)
  | `($u ⋘ $c) => `(Spec.Word.RotateLeft.rotateLeft $c $u)

/-- `x ‖ y`: core's `x ++ y`. -/
scoped infixl:65 " ‖ " => HAppend.hAppend

/-- `v += u` in a `do` block: `v := v + u`. -/
scoped syntax:lead (name := doAddAssign) ident " += " term : doElem

scoped macro_rules (kind := doAddAssign)
  | `(doElem| $v:ident += $u) => `(doElem| $v:ident := $v + $u)

/-- `v ⊕= u` in a `do` block: `v := v ⊕ u`. -/
scoped syntax:lead (name := doXorAssign) ident " ⊕= " term : doElem

scoped macro_rules (kind := doXorAssign)
  | `(doElem| $v:ident ⊕= $u) => `(doElem| $v:ident := $v ⊕ $u)

/-- `v ⋘= c` in a `do` block: `v := v ⋘ c`. -/
scoped syntax:lead (name := doRotateLeftAssign) ident " ⋘= " term : doElem

scoped macro_rules (kind := doRotateLeftAssign)
  | `(doElem| $v:ident ⋘= $c) => `(doElem| $v:ident := $v ⋘ $c)

end Spec.Notation
