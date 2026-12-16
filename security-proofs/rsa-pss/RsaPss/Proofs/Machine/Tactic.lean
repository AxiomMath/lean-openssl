module

public import RsaPss.Proofs.Machine.Basic
public import RsaPss.Proofs.Inverter

@[expose] public section

namespace RsaPss.Proofs.Mach

open PM Inverter

@[simp] theorem toNat_num (k : Nat) : (Val.num k).toNat = k := rfl
@[simp] theorem toBytes_bytes (b : List UInt8) : (Val.bytes b).toBytes = b := rfl
@[simp] theorem toNat_bytes (b : List UInt8) : (Val.bytes b).toNat = 0 := rfl
@[simp] theorem toBytes_num (k : Nat) : (Val.num k).toBytes = [] := rfl

macro "mach_simp" : tactic => `(tactic| simp only [execR, block, lit, litBytes, copy, upd, ins,
  pure_bind, bind_assoc, bind_map_left, bind_pure_comp, Functor.map_map, Function.comp_def,
  map_pure, Function.update_apply, Op.eval, toNat_num, toBytes_bytes, toNat_bytes,
  toBytes_num, List.map, reduceCtorEq,
  Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false, rN, rE, rY, rIn, rOut, rRes, rTries, c0, c1, cL, cK, cEm, cMLen, cB, cBL, cUnused, c256, cBC, cZeros8, cByte1, cByte0, cL8, c2L8, cPs, cPadL, cL1, c4, cEmpty, c8, cBits, cMLen1, cBLm, cMaxMask, c2L2, c2, c16385, c3073, c65, cByteBC, c7, cTop])

end RsaPss.Proofs.Mach
