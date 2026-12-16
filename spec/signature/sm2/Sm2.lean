module

public import Ecdsa
public import Sm3
-- Its `@[csimp]` lemmas make compiled code run `k • P` as double-and-add (see `Ecdsa.lean`).
public import EcCurveTheorems

/-!
# SM2 signature verification, with SM3, and its use in X.509

Sources: the SM2 signature of [ISO/IEC 14888-3:2018](https://www.iso.org/standard/76382.html)
§6.12, the same algorithm as the national standards GB/T 32918.2-2016 (the signature) and
GB/T 32918.5-2017 (the curve). The section numbers below are those of GB/T 32918, which has the
clause numbering of GM/T 0003-2012. The English editions of GM/T 0003-2012 are free to read:
[Part 2] and
[Part 5](http://www.gmbz.org.cn/upload/2018-07-24/1532401863206085511.pdf).
- `sm2Curve`: [Part 5 §2](http://www.gmbz.org.cn/upload/2018-07-24/1532401863206085511.pdf#page=3); the same curve is `curveSM2` of
  [RFC 8998 §3.2.1](https://www.rfc-editor.org/rfc/rfc8998#section-3.2.1). Neither gives the
  cofactor: `h = 1` comes from the key-exchange example of
  [Part 5 Annex B.2](http://www.gmbz.org.cn/upload/2018-07-24/1532401863206085511.pdf#page=7)
- `userHash`: `Z_A` of [Part 2 §5.5](http://www.gmbz.org.cn/upload/2018-07-24/1532401673138056311.pdf#page=6); `a`, `b` and the
  coordinates are byte strings of `Curve.fieldBytes` bytes
  ([Part 2 §5.5](http://www.gmbz.org.cn/upload/2018-07-24/1532401673138056311.pdf#page=6) refers to GB/T 32918.1-2016
  §4.2.5–§4.2.6 for them)
- `verify`: [Part 2 §7.1](http://www.gmbz.org.cn/upload/2018-07-24/1532401673138056311.pdf#page=8), steps B1–B7, with `H_v` = SM3;
  `onCurve` checks the public key as GB/T 32918.1-2016 §6.2.1 does
  ([Part 2 §5.3](http://www.gmbz.org.cn/upload/2018-07-24/1532401673138056311.pdf#page=5) refers to it), but for `[n]P_A = O`,
  which holds on `sm2Curve` (`h = 1`)
- `defaultId`: the identifier `ID` when none is agreed:
  [GB/T 35276-2017]
  §10, and RFC 8998 §3.2.1 for certificates
- `oidSm2Curve`: the identifier of the SM2 algorithm in Annex A of
  [GB/T 33560-2017](https://openstd.samr.gov.cn/bzgk/std/newGbInfo?hcno=252CF0F72A7BE339A56DEA7D774E8994)
  (GB/T 33560-2026 replaces it from 2026-12-01). In X.509 an SM2 key
  is an `id-ecPublicKey` with the named curve `oidSm2Curve`
  ([RFC 5480 §2.1.1](https://www.rfc-editor.org/rfc/rfc5480#section-2.1.1)), and its point is
  read by `Spec.Ecdsa.decodePoint sm2Curve`
- `verifyDer`: `verify` on the `SM2Signature` of [GB/T 35276-2017 §7.3][GB/T 35276-2017], a `SEQUENCE` of the
  `INTEGER`s `r` and `s`: the `ECDSA-Sig-Value` that `Spec.Ecdsa.decodeSigValue` reads

[Part 2]: http://www.gmbz.org.cn/upload/2018-07-24/1532401673138056311.pdf
[GB/T 35276-2017]: https://openstd.samr.gov.cn/bzgk/std/newGbInfo?hcno=2127A9F19CB5D7F20D17D334ECA63EE5
-/

namespace Spec.Sm2

open Spec.Ecdsa (Curve Point onCurve inRange decodeSigValue)
open Spec.Modarith (i2osp os2ip)
open Spec.Sm3 (sm3)

public def sm2Curve : Curve where
  p := 0xFFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF
  a := 0xFFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFC
  b := 0x28E9FA9E9D9F5E344D5A9E4BCF6509A7F39789F515AB8F92DDBCBD414D940E93
  gx := 0x32C4AE2C1F1981195F9904466A39C9948FE30BBFF2660BE1715A4589334C74C7
  gy := 0xBC3736A2F4F6779C59BDCEE36B692153D0A9877CC62A474002DF32E52139F0A0
  n := 0xFFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFF7203DF6B21C6052B53BBF40939D54123
  h := 1

/-- `Z_A = H₂₅₆(ENTL_A ‖ ID_A ‖ a ‖ b ‖ x_G ‖ y_G ‖ x_A ‖ y_A)`, or `none` for `P_A = O` or
an `ID_A` that is too long. -/
def userHash (c : Curve) (ID : List UInt8) : Point c → Option (Vector UInt8 32)
  | .zero => none
  | .some xA yA => do
    -- OpenSSL deviates from Part 2 §5.5: it rejects an `ID_A` of 8191 bytes too, whose length
    -- in bits fits in the two bytes of `ENTL_A`.
    guard (ID.length < 8191)
    let ENTL ← i2osp (8 * ID.length) 2
    let fields ← [c.a, c.b, c.gx, c.gy, xA, yA].mapM fun x => i2osp x.val c.fieldBytes
    return sm3 (ENTL ++ ID ++ fields.flatten)

/-- Whether `(r, s)` is a signature of the message `M` by the user with the identifier `ID` and
the public key `PA`. -/
def verify (c : Curve) (ID : List UInt8) (PA : Point c) (r s : Nat) (M : List UInt8) : Bool :=
  if onCurve c PA && inRange c r && inRange c s then
    match userHash c ID PA with
    | none => false
    | some ZA =>
      let e : ZMod c.n := os2ip (sm3 (ZA.toList ++ M)).toList
      let t : ZMod c.n := r + s
      if t = 0 then false
      else
        match (s • c.G + t • PA).x with
        | none => false
        | some x1 => e + (x1.val : ZMod c.n) = r
  else false

/-! ## X.509 -/

public def defaultId : List UInt8 := "1234567812345678".toUTF8.toList

/-- `1.2.156.10197.1.301`, as contents octets. -/
public def oidSm2Curve : List UInt8 := [0x2A, 0x81, 0x1C, 0xCF, 0x55, 0x01, 0x82, 0x2D]

/-- Whether `sig`, in DER, is a signature of the message `M` by the user with the identifier `ID`
and the public key `PA`. -/
public def verifyDer (ID : List UInt8) (PA : Point sm2Curve) (sig M : List UInt8) : Bool :=
  match decodeSigValue sig with
  | some (r, s) => verify sm2Curve ID PA r s M
  | none => false

end Spec.Sm2
