module

import all Init.Data.String.Defs

public import Sm2
public import EcdsaTheorems
import all Sm2
import all Sm3
import all Ecdsa
import all EcCurve
import all PrimeCurves
import all EcCurveTheorems
import all EcdsaTheorems
import all ZMod
import all ZModTheorems
import all Asn1
import all Block
import all Byte
import all CeilDiv
import all Endian
import all IntegerEncoding
import all Notation
import all Sha2

/-!
# SM2: theorems and examples for `Sm2.lean`

Sources:
- Examples: GB/T 32918.5-2017 Annex A.2, the same as Annex A.2 of the English edition of
  [GM/T 0003.5-2012](http://www.gmbz.org.cn/upload/2018-07-24/1532401863206085511.pdf): the
  signature of the message "message digest" with the identifier "1234567812345678"
-/

namespace Spec.Sm2

open Spec.Ecdsa

/-! ## Theorems -/

public instance : GoodCurve sm2Curve := ⟨by decide, by decide +kernel⟩

/-- `G` is on the curve, and `n` is its order. -/
public theorem sm2_generator :
    onCurve sm2Curve sm2Curve.G = true ∧ sm2Curve.n • sm2Curve.G = 0 := by
  have hG : onCurve sm2Curve sm2Curve.G = true := by decide +kernel
  refine ⟨hG, ?_⟩
  rw [smul_eq_doubleAndAdd (.inr hG)]
  decide +kernel

/-! ## Examples -/

-- The form of `p`, `a = −3`, and the identifiers.
example : sm2Curve.p = 2 ^ 256 - 2 ^ 224 - 2 ^ 96 + 2 ^ 64 - 1 ∧ sm2Curve.a = -3
    ∧ sm2Curve.fieldBytes = 32
    ∧ Spec.Asn1.encodeOid [1, 2, 156, 10197, 1, 301] = oidSm2Curve := by
  decide +kernel

-- A.2: the public key, `Z_A` and `e`.
example :
    let dA : ZMod sm2Curve.n :=
      0x3945208F7B2144B13F36E38AC6D39F95889393692860B51A42FB81EF4DF7C5B8
    let PA : Point sm2Curve :=
      .some 0x09F9DF311E5421A150DD7D161E4BC5C672179FAD1833FC076BB08FF356F35020
        0xCCEA490CE26775A52DC6EA718CC1AA600AED05FBF35E084A6632F6072DA9AD13
    let ZA : List UInt8 := [0xB2, 0xE1, 0x4C, 0x5C, 0x79, 0xC6, 0xDF, 0x5B, 0x85, 0xF4, 0xFE,
      0x7E, 0xD8, 0xDB, 0x7A, 0x26, 0x2B, 0x9D, 0xA7, 0xE0, 0x7C, 0xCB, 0x0E, 0xA9, 0xF4, 0x74,
      0x7B, 0x8C, 0xCD, 0xA8, 0xA4, 0xF3]
    let M : List UInt8 := [0x6D, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65, 0x20, 0x64, 0x69, 0x67,
      0x65, 0x73, 0x74]
    publicFromPrivate sm2Curve dA = PA
    ∧ (userHash sm2Curve defaultId PA).map Vector.toList = some ZA
    ∧ Spec.Modarith.os2ip (Spec.Sm3.sm3 (ZA ++ M)).toList
      = 0xF0B43E94BA45ACCAACE692ED534382EB17E6AB5A19CE7B31F4486FDFC0D28640 := by
  intro dA PA ZA M
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  rw [publicFromPrivate, smul_zmod, smul_eq_doubleAndAdd (.inr (by decide +kernel))]
  decide +kernel

-- A.2: the signature `(r, s)`, in DER.
example :
    let PA : Point sm2Curve :=
      .some 0x09F9DF311E5421A150DD7D161E4BC5C672179FAD1833FC076BB08FF356F35020
        0xCCEA490CE26775A52DC6EA718CC1AA600AED05FBF35E084A6632F6072DA9AD13
    let M : List UInt8 := [0x6D, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65, 0x20, 0x64, 0x69, 0x67,
      0x65, 0x73, 0x74]
    let sig : List UInt8 := [0x30, 0x46, 0x02, 0x21, 0x00, 0xF5, 0xA0, 0x3B, 0x06, 0x48, 0xD2,
      0xC4, 0x63, 0x0E, 0xEA, 0xC5, 0x13, 0xE1, 0xBB, 0x81, 0xA1, 0x59, 0x44, 0xDA, 0x38, 0x27,
      0xD5, 0xB7, 0x41, 0x43, 0xAC, 0x7E, 0xAC, 0xEE, 0xE7, 0x20, 0xB3, 0x02, 0x21, 0x00, 0xB1,
      0xB6, 0xAA, 0x29, 0xDF, 0x21, 0x2F, 0xD8, 0x76, 0x31, 0x82, 0xBC, 0x0D, 0x42, 0x1C, 0xA1,
      0xBB, 0x90, 0x38, 0xFD, 0x1F, 0x7F, 0x42, 0xD4, 0x84, 0x0B, 0x69, 0xC4, 0x85, 0xBB, 0xC1,
      0xAA]
    verifyDer defaultId PA sig M = true := by
  intro PA M sig
  have h : decodeSigValue sig = some
      (0xF5A03B0648D2C4630EEAC513E1BB81A15944DA3827D5B74143AC7EACEEE720B3,
        0xB1B6AA29DF212FD8763182BC0D421CA1BB9038FD1F7F42D4840B69C485BBC1AA) := by
    decide +kernel
  rw [verifyDer, h]
  dsimp only
  rw [verify]
  simp (disch := decide +kernel) only [smul_zmod, smul_eq_doubleAndAdd]
  decide +kernel

-- On `toyCurve`, with `P_A = 2G = (6, 3)`: a signature of "d", the same signature of "e" and
-- with the identifier "abc", `r = 0`, `s = n`, `r + s = n` (`t = 0`), a key not on the curve,
-- and an identifier of 8191 bytes.
example :
    let PA : Point toyCurve := .some 6 3
    verify toyCurve defaultId PA 6 9 [0x64] = true
    ∧ verify toyCurve defaultId PA 6 9 [0x65] = false
    ∧ verify toyCurve [0x61, 0x62, 0x63] PA 6 9 [0x64] = false
    ∧ verify toyCurve defaultId PA 0 9 [0x64] = false
    ∧ verify toyCurve defaultId PA 6 19 [0x64] = false
    ∧ verify toyCurve defaultId PA 6 13 [0x64] = false
    ∧ verify toyCurve defaultId (.some 5 2) 6 9 [0x64] = false
    ∧ userHash toyCurve (List.replicate 8191 0) PA = none := by
  decide +kernel

end Spec.Sm2
