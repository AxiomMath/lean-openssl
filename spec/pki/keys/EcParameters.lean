module

public import X509
public import Ecdsa
public import EcBinary
public import Sm2
import all X509

/-!
# The curve of an elliptic-curve key

Sources: the `ECParameters` of
[RFC 3279 §2.3.5](https://www.rfc-editor.org/rfc/rfc3279#section-2.3.5): a `namedCurve` of
[RFC 5480 §2.1.1](https://www.rfc-editor.org/rfc/rfc5480#section-2.1.1) (spec/signature/ecdsa,
spec/curves/binary, spec/signature/sm2), or a `specifiedCurve`, with the `Characteristic-two` field and
its bases of [SEC 1 v2.0 Appendix C.1](https://www.secg.org/sec1-v2.pdf#page=106) and
[§2.1.2](https://www.secg.org/sec1-v2.pdf#page=10).
-/

namespace Spec.Keys

open Spec.Asn1 (Tlv tagOid tagOctetString primitive? sequence? int? bitString?)
open Spec.X509 (OpenValue)
open Spec.Modarith (os2ip)

/-- ANSI X9.62's `id-fieldType.n`, `1.2.840.10045.1.n`. -/
def fieldType (n : List Nat) : List Nat := [1, 2, 840, 10045, 1] ++ n
def primeField : List Nat := fieldType [1]
def characteristicTwoField : List Nat := fieldType [2]
def tpBasis : List Nat := fieldType [2, 3, 2]
def ppBasis : List Nat := fieldType [2, 3, 3]

/-- What a named curve is matched by in `specifiedCurve` parameters: the field type and its
parameters, `a`, `b`, the encoded base point, the order and the cofactor. The values of the version
and the seed do not count. -/
public structure SpecifiedCurve where
  fieldType : List Nat
  field : Tlv
  a : Nat
  b : Nat
  base : List UInt8
  order : Int
  cofactor : Option Int

def SpecifiedCurve.ofOctets? (octets : List UInt8) : Option SpecifiedCurve :=
  match (Spec.Asn1.readBerDistinguished octets).bind sequence? with
  | some (version :: fieldID :: curve :: base :: order :: rest) =>
    match sequence? fieldID, sequence? curve, primitive? tagOctetString base, int? order with
    | some [fieldType, field], some (a :: b :: seed), some g, some n =>
      -- An empty seed fails: unspecified in RFC 3279 §2.3.5; OpenSSL's choice.
      let seedOk := seed.all fun s => (bitString? s).any (!·.bytes.isEmpty)
      -- OpenSSL deviates from RFC 3279 §2.3.5 (`version` is `ecpVer1`): it accepts any version
      -- from −2^31 to 2^31 − 1, in the fewest octets.
      let versionOk := (int? version).any fun v => -2 ^ 31 ≤ v ∧ v < 2 ^ 31
      match Spec.Asn1.oid? fieldType, primitive? tagOctetString a, primitive? tagOctetString b,
          rest.mapM int? with
      | some fieldType, some a, some b, some cofactor =>
        if cofactor.length ≤ 1 ∧ seed.length ≤ 1 ∧ seedOk ∧ versionOk then
          some ⟨fieldType, field, os2ip a, os2ip b, g, n, cofactor.head?⟩
        else none
      | _, _, _, _ => none
    | _, _, _, _ => none
  | _ => none

/-- These are the parameters of the prime curve `c`; `a` and `b` are compared modulo `p`, so
values of `p` or more also match. -/
def SpecifiedCurve.isPrime (s : SpecifiedCurve) (c : Spec.Ecdsa.Curve) : Bool :=
  s.fieldType = primeField ∧ int? s.field = some (c.p : Int) ∧ (s.a : ZMod c.p) = c.a ∧
    (s.b : ZMod c.p) = c.b ∧ s.order = c.n ∧
    Spec.Ecdsa.decodePoint c s.base = some (.some c.gx c.gy)

/-- The reduction polynomial of a `Characteristic-two` field with a trinomial or pentanomial
basis: `xᵐ + xᵏ + 1` with `m > k > 0`, or `xᵐ + xᵏ³ + xᵏ² + xᵏ¹ + 1` with
`m > k3 > k2 > k1 > 0`. -/
def characteristicTwo? (field : Tlv) : Option Nat :=
  let value (t : Tlv) : Option Nat := (int? t).bind fun i => if 0 ≤ i then some i.toNat else none
  -- OpenSSL deviates from RFC 3279 §2.3.5 (`m` and the pentanomial's `k1`, `k2`, `k3` are
  -- INTEGERs): it reads them as 32-bit integers, and refuses values from 2^31 on.
  let value32 (t : Tlv) : Option Nat := (value t).bind fun n => if n < 2 ^ 31 then some n else none
  match sequence? field with
  | some [m, basis, parameters] =>
    match value32 m, Spec.Asn1.oid? basis with
    | some m, some basis =>
      if basis = tpBasis then
        (value parameters).bind fun k => if m > k ∧ k > 0 then some (2 ^ m + 2 ^ k + 1) else none
      else if basis = ppBasis then
        match (sequence? parameters).map (·.map value32) with
        | some [some k1, some k2, some k3] =>
          if m > k3 ∧ k3 > k2 ∧ k2 > k1 ∧ k1 > 0 then
            some (2 ^ m + 2 ^ k3 + 2 ^ k2 + 2 ^ k1 + 1)
          else none
        | _ => none
      -- A normal basis matches no named curve.
      else none
    | _, _ => none
  | _ => none

/-- The named binary curve of these parameters; `a` and `b` are compared modulo the reduction
polynomial. -/
def SpecifiedCurve.binary? (s : SpecifiedCurve) : Option Spec.EcBinary.BinaryCurve :=
  if s.fieldType = characteristicTwoField then
    (characteristicTwo? s.field).bind fun f =>
      (Spec.EcBinary.namedCurves.map (·.2)).find? fun c =>
        f = c.f ∧ Spec.EcBinary.polyMod s.a f = c.a.val ∧
          Spec.EcBinary.polyMod s.b f = c.b.val ∧ s.order = c.n ∧
          Spec.EcBinary.decodePublicKey c s.base = some (.some c.gx c.gy)
  else none

/-- The named curve of `id-ecPublicKey` parameters: by its OID (`ofOid`), or by its
`specifiedCurve` parameters (`ofParameters`). -/
-- OpenSSL deviates from RFC 5480 §2.1.1 (specifiedCurve MUST NOT be used): it takes the named
-- curve with these parameters; and from RFC 3279 §2.3.5: it ignores the cofactor's value, but not
-- that it is negative.
def curve? {α : Type} (ofOid : List UInt8 → Option α) (ofParameters : SpecifiedCurve → Option α) :
    Option OpenValue → Option α
  | some (.primitive n oid) => if n = tagOid then ofOid oid else none
  | some (.encoded octets) => (SpecifiedCurve.ofOctets? octets).bind fun s =>
    if s.cofactor.all (0 ≤ ·) then ofParameters s else none
  | none => none

public def primeCurve? : Option OpenValue → Option Spec.Ecdsa.Curve :=
  curve? Spec.Ecdsa.curveOfOid fun s => (Spec.Ecdsa.namedCurves.map (·.2)).find? s.isPrime

public def binaryCurve? : Option OpenValue → Option Spec.EcBinary.BinaryCurve :=
  curve? Spec.EcBinary.curveOfOid SpecifiedCurve.binary?

/-- The parameters of the SM2 curve of spec/signature/sm2: its OID, or its `specifiedCurve`
parameters. -/
-- OpenSSL deviates from RFC 5480 §2.1.1 (specifiedCurve MUST NOT be used): it takes the named
-- curve with these parameters, the SM2 curve too, whose key is an SM2 one.
public def sm2Parameters (parameters : Option OpenValue) : Bool :=
  (curve? (fun oid => if oid = Spec.Sm2.oidSm2Curve then some () else none)
    (fun s => if s.isPrime Spec.Sm2.sm2Curve then some () else none) parameters).isSome

/-- The binary curve and the base point's octets of explicit characteristic-two parameters, named
or not, as written (`a` and `b` modulo the reduction polynomial; only `f`, `a` and `b` are read),
of any order and cofactor, the base point not empty: what decoding the parameters decodes the base
point on. -/
-- Unspecified in RFC 3279 §2.3.5; OpenSSL's choice: it builds the curve of the parameters, with
-- `m` at most 661, and decodes the base point on it before it checks the order and the cofactor
-- and refuses a curve that is not named.
public def binaryBaseOfParameters? (octets : List UInt8) :
    Option (Spec.EcBinary.BinaryCurve × List UInt8) := do
  let s ← SpecifiedCurve.ofOctets? octets
  if s.fieldType ≠ characteristicTwoField ∨ s.base = [] then none
  let f ← characteristicTwo? s.field
  if f.log2 ≤ 661 then
    some (⟨f, ⟨Spec.EcBinary.polyMod s.a f⟩, ⟨Spec.EcBinary.polyMod s.b f⟩, ⟨0⟩, ⟨0⟩,
      s.order.toNat, 0⟩, s.base)
  else none

end Spec.Keys
