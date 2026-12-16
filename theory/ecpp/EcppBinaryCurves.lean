module

public import EcppBinaryCurves.Sect233k1
public import EcppBinaryCurves.Sect233r1
public import EcppBinaryCurves.Sect239k1
public import EcppBinaryCurves.Sect283k1
public import EcppBinaryCurves.Sect283r1
public import EcppBinaryCurves.Sect409k1
public import EcppBinaryCurves.Sect409r1
public import EcppBinaryCurves.Sect571k1
public import EcppBinaryCurves.Sect571r1
public import EcppBinaryCurves.C2pnb272w1
public import EcppBinaryCurves.C2pnb304w1
public import EcppBinaryCurves.C2pnb368w1
public import EcppBinaryCurves.C2tnb239v1
public import EcppBinaryCurves.C2tnb239v2
public import EcppBinaryCurves.C2tnb239v3
public import EcppBinaryCurves.C2tnb359v1
public import EcppBinaryCurves.C2tnb431r1

@[expose] public section

/-!
# The group orders of the named binary curves are prime

For each of the 17 named binary curves in spec/curves/binary with `n ≥ 2^223`, one module checks
an Atkin–Morain certificate from PARI/GP's `primecert`. Its ECPP steps (`IsPrime.of_ecpp`) end in
a Pocklington certificate (`IsPrime.of_pocklington_powMod`). The kernel checks each step
(`decide +kernel`).
-/

namespace Spec.Ecpp

open Spec.PrimeField

/-- The group orders `n` of the 17 curves, in the order of the imports above. -/
def binaryCurveOrders : List Nat :=
  [0x8000000000000000000000000000069D5BB915BCD46EFB1AD5F173ABDF,
    0x1000000000000000000000000000013E974E72F8A6922031D2603CFE0D7,
    0x2000000000000000000000000000005A79FEC67CB6E91F1C1DA800E478A5,
    0x1FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE9AE2ED07577265DFF7F94451E061E163C61,
    0x3FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEF90399660FC938A90165B042A7CEFADB307,
    0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE5F83B2D4EA20400EC4557D5ED3E3E7CA5B4B5C83B8E01E5FCF,
    0x10000000000000000000000000000000000000000000000000001E2AAD6A612F33307BE5FA47C3C9E052F838164CD37D9A21173,
    0x20000000000000000000000000000000000000000000000000000000000000000000000131850E1F19A63E4B391A8DB917F4138B630D84BE5D639381E91DEB45CFE778F637C1001,
    0x3FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE661CE18FF55987308059B186823851EC7DD9CA1161DE93D5174D66E8382E9BB2FE84E47,
    0x100FAF51354E0E39E4892DF6E319C72C8161603FA45AA7B998A167B8F1E629521,
    0x101D556572AABAC800101D556572AABAC8001022D5C91DD173F8FB561DA6899164443051D,
    0x10090512DA9AF72B08349D98A5DD4C7B0532ECA51CE03E2D10F3B7AC579BD87E909AE40A6F131E9CFCE5BD967,
    0x2000000000000000000000000000000F4D42FFE1492A4993F1CAD666E447,
    0x1555555555555555555555555555553C6F2885259C31E3FCDF154624522D,
    0xCCCCCCCCCCCCCCCCCCCCCCCCCCCCCAC4912D2D9DF903EF9888B8A0E4CFF,
    0x1AF286BCA1AF286BCA1AF286BCA1AF286BCA1AF286BC9FB8F6B85C556892C20A7EB964FE7719E74F490758D3B,
    0x340340340340340340340340340340340340340340340340340340323C313FAB50589703B5EC68D3587FEC60D161CC149C1AD4A91]

theorem binaryCurveOrders_prime : ∀ n ∈ binaryCurveOrders, IsPrime n := by
  simp only [binaryCurveOrders, List.mem_cons, List.not_mem_nil, or_false]
  rintro n (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl)
  · exact sect233k1_n_prime
  · exact sect233r1_n_prime
  · exact sect239k1_n_prime
  · exact sect283k1_n_prime
  · exact sect283r1_n_prime
  · exact sect409k1_n_prime
  · exact sect409r1_n_prime
  · exact sect571k1_n_prime
  · exact sect571r1_n_prime
  · exact c2pnb272w1_n_prime
  · exact c2pnb304w1_n_prime
  · exact c2pnb368w1_n_prime
  · exact c2tnb239v1_n_prime
  · exact c2tnb239v2_n_prime
  · exact c2tnb239v3_n_prime
  · exact c2tnb359v1_n_prime
  · exact c2tnb431r1_n_prime

end Spec.Ecpp
