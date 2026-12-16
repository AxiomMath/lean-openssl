module

public import EcBinary
import all EcBinary
import all BinaryCurves
import all Asn1
import all IntegerEncoding
import all CeilDiv
import all Endian
import all Block
import all Byte
import all Notation

/-!
# Elliptic curves over binary fields: theorems and examples for `EcBinary.lean`

Sources:
- Examples: SEC 2 v1.0 §3.2.1 (the compressed form of `G`)
-/

namespace Spec.EcBinary

open Spec.Modarith (bits i2osp)

/-! ## Theorems -/

/-- `a⁻¹` is an inverse of `a`, or `0`. -/
theorem mul_inv_or {f : Nat} (a : Fe f) : a * a⁻¹ = 1 ∨ a⁻¹ = 0 := by
  show a * (if a * _ = 1 then _ else 0) = 1 ∨ (if a * _ = 1 then _ else 0) = 0
  split <;> simp_all

/-- `solveQuadratic β` solves `z² + z = β`. -/
theorem solveQuadratic_spec {f : Nat} {β z : Fe f} (h : solveQuadratic β = some z) :
    z ^ 2 + z = β := by
  unfold solveQuadratic at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h; assumption
  · cases h

/-! ## Examples -/

/-- `F_2^5` with `f = x⁵ + x² + 1`, and `y² + xy = x³ + x² + 3`: 38 points, `G` of order 19. -/
def toyCurve : BinaryCurve := ⟨0b100101, 1, 3, 5, 11, 19, 2⟩

-- `(x⁴ + x³ + x)(x⁴ + x² + x + 1) = x⁴`, `x · (x⁴ + x) = 1`, and `0⁻¹ = 0`.
example : (26 * 23 : Fe 0b100101) = 16 ∧ (2 : Fe 0b100101)⁻¹ = 18 ∧ (0 : Fe 0b100101)⁻¹ = 0
    ∧ (2 * 18 : Fe 0b100101) = 1 := by
  decide

example : toyCurve.m = 5 ∧ toyCurve.fieldBytes = 1 ∧ onCurve toyCurve toyCurve.G = true
    ∧ onCurve toyCurve (.some 5 12) = false ∧ onCurve toyCurve (.some 37 11) = false
    ∧ onCurve toyCurve 0 = false := by
  decide

-- The rules: `2G = (28, 30)`, `G + 2G = (23, 23)`, `G + (−G) = O` with `−G = (5, 5 + 11)`,
-- `(0, 26)` of order 2, and `O + G = G`.
example : toyCurve.G + toyCurve.G = .some 28 30 ∧ toyCurve.G + .some 28 30 = .some 23 23
    ∧ toyCurve.G + .some 5 14 = 0 ∧ (.some 0 26 + .some 0 26 : Point toyCurve) = 0
    ∧ 0 + toyCurve.G = toyCurve.G := by
  decide

example : 19 • toyCurve.G = 0 ∧ 18 • toyCurve.G = .some 5 14 ∧ 3 • toyCurve.G = .some 23 23
    ∧ (2 • toyCurve.G).x = some 28 := by
  decide

-- `03 ‖ X` and `02 ‖ X` for `G` and `−G`, `x = 0` with either `ỹ`, an `x` with no point,
-- `04 ‖ X ‖ Y`, a point off the curve, an `x` of degree 5, and a wrong length.
example : decodePublicKey toyCurve [0x03, 0x05] = some toyCurve.G
    ∧ decodePublicKey toyCurve [0x02, 0x05] = some (.some 5 14)
    ∧ decodePublicKey toyCurve [0x02, 0x00] = some (.some 0 26)
    ∧ decodePublicKey toyCurve [0x03, 0x00] = some (.some 0 26)
    ∧ decodePublicKey toyCurve [0x02, 0x01] = none
    ∧ decodePublicKey toyCurve [0x04, 0x05, 0x0B] = some toyCurve.G
    ∧ decodePublicKey toyCurve [0x04, 0x05, 0x0C] = none
    ∧ decodePublicKey toyCurve [0x04, 0x25, 0x0B] = none
    ∧ decodePublicKey toyCurve [0x04, 0x05] = none := by
  decide +kernel

-- `O` as `00` (and nothing longer), and the hybrid forms: `07` for `G` (`ỹ = 1`), `06` for `−G`,
-- `06` for `x = 0` (`ỹ = 0`), the wrong bit, and a point off the curve.
example : decodePublicKey toyCurve [0x00] = some 0 ∧ decodePublicKey toyCurve [0x00, 0x05] = none
    ∧ decodePublicKey toyCurve [0x01] = none ∧ decodePublicKey toyCurve [] = none
    ∧ decodePublicKey toyCurve [0x07, 0x05, 0x0B] = some toyCurve.G
    ∧ decodePublicKey toyCurve [0x06, 0x05, 0x0E] = some (.some 5 14)
    ∧ decodePublicKey toyCurve [0x06, 0x00, 0x1A] = some (.some 0 26)
    ∧ decodePublicKey toyCurve [0x06, 0x05, 0x0B] = none
    ∧ decodePublicKey toyCurve [0x07, 0x00, 0x1A] = none
    ∧ decodePublicKey toyCurve [0x07, 0x05, 0x0C] = none := by
  decide +kernel

/-! ### The curves -/

-- `m`, and `G` on each curve.
example : [sect233k1, sect233r1, sect239k1, sect283k1, sect283r1, sect409k1, sect409r1, sect571k1,
      sect571r1, c2pnb272w1, c2pnb304w1, c2pnb368w1, c2tnb239v1, c2tnb239v2, c2tnb239v3,
      c2tnb359v1, c2tnb431r1].map (fun c => (c.m, onCurve c c.G))
    = [(233, true), (233, true), (239, true), (283, true), (283, true), (409, true), (409, true),
      (571, true), (571, true), (272, true), (304, true), (368, true), (239, true), (239, true),
      (239, true), (359, true), (431, true)]
    ∧ sect233k1.fieldBytes = 30 ∧ sect571r1.fieldBytes = 72 := by
  decide +kernel

-- The same for the curves of order below 224 bits.
example : [sect113r1, sect113r2, sect131r1, sect131r2, sect163k1, sect163r1, sect163r2, sect193r1,
      sect193r2, c2pnb163v1, c2pnb163v2, c2pnb163v3, c2pnb176w1, c2tnb191v1, c2tnb191v2,
      c2tnb191v3, c2pnb208w1, wtls1].map (fun c => (c.m, bits c.n, onCurve c c.G))
    = [(113, 113, true), (113, 113, true), (131, 131, true), (131, 131, true), (163, 163, true),
      (163, 162, true), (163, 163, true), (193, 193, true), (193, 193, true), (163, 163, true),
      (163, 162, true), (163, 162, true), (176, 161, true), (191, 191, true), (191, 190, true),
      (191, 189, true), (208, 193, true), (113, 112, true)] := by
  decide +kernel

-- The compressed form of `G` in SEC 2 v1.0 §3.2.1.
example : decodePublicKey sect113r1 ((i2osp 0x03009D73616F35F4AB1407D73562C10F 16).getD [])
    = some sect113r1.G := by
  decide +kernel

-- `1.3.132.0.26`, `1.2.840.10045.3.0.16`, `2.23.43.1.4.11`, `2.23.43.1.4.1`, and P-256's
-- `1.2.840.10045.3.1.7`.
example : curveOfOid [0x2B, 0x81, 0x04, 0x00, 0x1A] = some sect233k1
    ∧ curveOfOid [0x67, 0x2B, 0x01, 0x04, 0x01] = some wtls1
    ∧ curveOfOid [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x00, 0x10] = some c2pnb272w1
    ∧ curveOfOid [0x67, 0x2B, 0x01, 0x04, 0x0B] = some sect233r1
    ∧ curveOfOid [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07] = none := by
  decide +kernel

end Spec.EcBinary
