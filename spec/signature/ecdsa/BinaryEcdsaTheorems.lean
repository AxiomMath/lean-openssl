module

public import BinaryEcdsa
public import Sha2
import all EcBinaryTheorems
import all EcBinary
import all BinaryEcdsa
import all BinaryCurves
import all Ecdsa
import all Asn1
import all IntegerEncoding
import all CeilDiv
import all Endian
import all Sha2
import all Block
import all Byte
import all Notation

/-!
# ECDSA verification on binary curves: examples

Sources: [RFC 6979 Appendix A.2.9](https://www.rfc-editor.org/rfc/rfc6979#appendix-A.2.9)
for the K-233 signature with SHA-256.
-/

namespace Spec.EcBinary

open Spec.Modarith (bits i2osp)
open Spec.Ecdsa (bits2int decodeSigValue)

/-! ## Examples -/

-- `Q = 7G`, and the signature `(11, 12)` of `sample` with SHA-256 (`e = 21`, `k = 5`).
example :
    let H := (Spec.Sha2.hashFunction .sha256).hash [0x73, 0x61, 0x6d, 0x70, 0x6c, 0x65]
    7 • toyCurve.G = .some 7 23 ∧ verify toyCurve (.some 7 23) 11 12 H = true
    ∧ verify toyCurve (.some 7 23) 11 13 H = false
    ∧ verify toyCurve (.some 7 23) 0 12 H = false := by
  decide +kernel

/-! ### RFC 6979 A.2.9: K-233, SHA-256 and the message "sample"

The kernel is too slow for `u₁G` and `u₂Q` on a real curve (compiled code runs `verifyDer` on it
in about 0.2 s), so the example gives them. -/

-- `U` from the octets of the public key, `(r, s)` in DER, and SEC 1 §4.1.4 steps 1 and 3–8, with
-- `u₁G` and `u₂Q` given.
example :
    let U : Point sect233k1 := .some 0x0682886F36C68473C1A221720C2B12B9BE13458BA907E1C4736595779F2
      0x1B20639B41BE0927090999B7817A3B3928D20503A39546044EC13A10309
    let r := 0x38AD9C1D2CB29906E7D63C24601AC55736B438FB14F4093D6C32F63A10
    let s := 0x647AAD2599C21B6EE89BE7FF957D98F684B7921DE1FD3CC82C079624F4
    let n := sect233k1.n
    let e := bits2int (bits n)
      ((Spec.Sha2.hashFunction .sha256).hash [0x73, 0x61, 0x6d, 0x70, 0x6c, 0x65]).toList
    let w := Nat.powMod s (n - 2) n
    let u₁G : Point sect233k1 := .some 0xFBEB3586004D9EF8684384508BA44A41F152595D25862C4AD460FC6212
      0x61C0FF3BDE5A692FB392DBD574DD3A6DEF35BAB404186FC15EDD551E72
    let u₂Q : Point sect233k1 := .some 0x18C8A42FB2A3E5279AD5DAD0382246C4448E11ABDA301A6F9CEB748B6AC
      0x18C1F8A1C7582893708DF1005F5A41674AA0C50CC5513808BD1C1450763
    decodePublicKey sect233k1 ((i2osp 0x400682886F36C68473C1A221720C2B12B9BE13458BA907E1C4736595779F201B20639B41BE0927090999B7817A3B3928D20503A39546044EC13A10309 61).getD []) = some U
    ∧ decodeSigValue ((i2osp 0x303E021D38AD9C1D2CB29906E7D63C24601AC55736B438FB14F4093D6C32F63A10021D647AAD2599C21B6EE89BE7FF957D98F684B7921DE1FD3CC82C079624F4 64).getD []) = some (r, s)
    ∧ onCurve sect233k1 U ∧ inRange sect233k1 r ∧ inRange sect233k1 s
    ∧ e * w % n = 0x158C6487500E6C1195251E935E77B5ABE165373E48537E9BECAE726BE3
    ∧ r * w % n = 0x3EE2CE04FFD63B9060190550960E2356388ACB89E0DBD29EC9C468865D
    ∧ onCurve sect233k1 u₁G ∧ onCurve sect233k1 u₂Q
    ∧ (u₁G + u₂Q).x.map (·.val % n) = some r := by
  decide +kernel

end Spec.EcBinary
