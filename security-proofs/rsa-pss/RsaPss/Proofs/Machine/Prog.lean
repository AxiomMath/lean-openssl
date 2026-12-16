module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Tactic
import all RsaPss.Proofs.Machine.Inv
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import all RsaPss.Proofs.Euf.Program
import IntegerEncodingTheorems
import all IntegerEncoding
import all Endian
import all RsaVerify
import all CeilDiv

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction Euf.Program

variable {L n e y : Nat}

theorem toList_ofFn_getD (l : List UInt8) (k : Nat) :
    (Vector.ofFn fun i : Fin L => l.getD (k + i) 0).toList =
      (l.drop k ++ List.replicate L 0).take L := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [Vector.toList_ofFn, List.getElem_ofFn, List.getElem_take]
  rw [List.getD_eq_getElem?_getD]
  have hiL : i < L := by simpa using h1
  by_cases hi : k + i < l.length
  · rw [List.getElem_append_left (by simp; omega)]
    simp [hi]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [List.getElem?_eq_none (by omega : l.length ≤ k + i)]

theorem xor_clearTop (k : Nat) (a : UInt8) :
    a ^^^ UInt8.ofNat (a.toNat % 2 ^ (8 - k)) = topBits k a := by
  apply UInt8.toNat_inj.mp
  rw [topBits_toNat, UInt8.toNat_xor, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) a.toNat_lt),
    ← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 8 - k
  · simp [hi, Nat.not_le.2 hi]
  · simp [hi, Nat.le_of_not_lt hi]

theorem program_spec {yr sr b : Nat}
    (hb : yr = 52 ∧ sr = 60 ∧ b = 70 ∨ yr = 142 ∧ sr = 130 ∧ b = 150)
    {w : View} (hC : Consts L n e y w.1) {yv : Nat} {salt : List UInt8}
    (hy : (w.1 yr).toNat = yv) (hs : w.1 sr = .bytes salt) :
    (fun w' => (w'.1 b, w'.1 (b + 1))) <$> execR (program yr sr b) w =
      (fun u => (Val.bytes (pH L n yv).toList, Val.bytes (pMask L n yv salt u))) <$>
        sampleList (mgfBlocks L n * L) := by
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [Inverter.program]
    mach_simp
    simp only [hC.hEm, hC.hMLen, hC.hPadL, hC.hL, hC.h0, hC.hPs, hC.hByte1, hC.hBL, hC.hByte0,
      hC.h1, hC.hUnused, hC.hMLen1, hC.hBLm, hy, hs, toNat_num, toBytes_bytes]
    congr 1; funext u
    have hu : List.take 1 (u ++ [0]) = [u.headD 0] := by cases u <;> rfl
    simp only [hu, List.zipWith_cons_cons, List.zipWith_nil_left, i2osp_zero, xor_clearTop,
      pH, pEM, pMask, pDB, pFree, unused, toList_ofFn_getD, Nat.sub_sub]
    rfl

def blockEntry (L : Nat) (hb mk : List UInt8) (c : Nat) : List UInt8 × List UInt8 :=
  (hb ++ (i2osp c 4).getD [], (mk.drop (c * L) ++ List.replicate L 0).take L ++ [0])

theorem insertBlocks_spec {h m b : Nat}
    (hr : h = 70 ∧ m = 71 ∧ b = 90 ∨ h = 150 ∧ m = 151 ∧ b = 180)
    {w : View} (hC : Consts L n e y w.1) {hb mk : List UInt8}
    (hh : w.1 h = .bytes hb) (hm : w.1 m = .bytes mk) :
    ∃ w', execR (insertBlocks h m b) w = pure w' ∧
      w'.2 = Function.update w.2 0 (w.2 0 ++ (List.range (mgfBlocks L n)).map (blockEntry L hb mk)) := by
  have hl := loopR_inv (cond := c1) (body := execR (block [
      .op (b + 1) .i2osp [b, c4],
      .op (b + 2) .append [h, b + 1],
      .op (b + 3) .mul [b, cL],
      .op (b + 4) .drop [b + 3, m],
      .op (b + 5) .append [b + 4, cPadL],
      .op (b + 6) .take [cL, b + 5],
      .op (b + 7) .append [b + 6, cByte0],
      .insert 0 (b + 2) (b + 7),
      .op b .add [b, c1]]))
    (fun k u => k ≤ mgfBlocks L n ∧ Consts L n e y u.1 ∧ u.1 h = .bytes hb ∧ u.1 m = .bytes mk ∧
      u.1 b = .num (mgfBlocks L n - k) ∧ u.2 = Function.update w.2 0
        (w.2 0 ++ (List.range (mgfBlocks L n - k)).map (blockEntry L hb mk)))
    (fun _ _ ⟨_, hCu, _⟩ => by rw [hCu.h1]; simp) ?_ (mgfBlocks L n) (upd w b (.num 0)) ?_
  · obtain ⟨u', hu', -, -, -, -, -, ht⟩ := hl
    refine ⟨u', ?_, by simpa using ht⟩
    rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · show (pure (upd w _ (Op.eval .add [w.1 c0, w.1 c0])) : ProbComp View) >>=
          (fun v => loopR c1 (execR _) (v.1 cB).toNat v) = pure u'
      simp only [pure_bind, Op.eval, hC.h0, toNat_num, upd, Function.update_apply,
        Nat.reduceEqDiff, ite_false, cB, hC.hB] at hu' ⊢
      exact hu'
  · rintro k u ⟨hk, hCu, hhu, hmu, hbu, htu⟩
    rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · refine ⟨_, by mach_simp; rfl, ?_⟩
      simp only [hCu.h4, hCu.hL, hCu.hPadL, hCu.hByte0, hCu.h1, hhu, hmu, hbu, toNat_num,
        toBytes_bytes]
      refine ⟨by omega, by simpa [constRegs] using hCu, by simpa using hhu, by simpa using hmu,
        by simp; omega, ?_⟩
      rw [htu]
      funext t
      by_cases ht0 : t = 0
      · subst ht0
        have : mgfBlocks L n - k = mgfBlocks L n - (k + 1) + 1 := by omega
        simp [this, List.range_succ, blockEntry]
      · simp [ht0]
  · rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · exact ⟨le_rfl, by simpa [upd, constRegs] using hC, by simpa [upd] using hh,
        by simpa [upd] using hm, by simp [upd], by simp [upd]⟩

theorem insertBlocks_eq {h m b : Nat}
    (hr : h = 70 ∧ m = 71 ∧ b = 90 ∨ h = 150 ∧ m = 151 ∧ b = 180)
    {w : View} (hC : Consts L n e y w.1) {hb mk : List UInt8}
    (hh : w.1 h = .bytes hb) (hm : w.1 m = .bytes mk) :
    execR (insertBlocks h m b) w = pure (detOut (insertBlocks h m b) w) := by
  obtain ⟨w', h', -⟩ := insertBlocks_spec hr hC hh hm
  rw [h', detOut_eq h']

theorem insertBlocks_reg {h m b : Nat}
    (hr : h = 70 ∧ m = 71 ∧ b = 90 ∨ h = 150 ∧ m = 151 ∧ b = 180)
    {w : View} (hC : Consts L n e y w.1) {hb mk : List UInt8}
    (hh : w.1 h = .bytes hb) (hm : w.1 m = .bytes mk) {r : Nat}
    (hrw : r ∉ writes (insertBlocks h m b)) : (detOut (insertBlocks h m b) w).1 r = w.1 r :=
  (detOut_frame (insertBlocks_eq hr hC hh hm)).1 r hrw

theorem insertBlocks_tabs {h m b : Nat}
    (hr : h = 70 ∧ m = 71 ∧ b = 90 ∨ h = 150 ∧ m = 151 ∧ b = 180)
    {w : View} (hC : Consts L n e y w.1) {hb mk : List UInt8}
    (hh : w.1 h = .bytes hb) (hm : w.1 m = .bytes mk) :
    (detOut (insertBlocks h m b) w).2 =
      Function.update w.2 0 (w.2 0 ++ (List.range (mgfBlocks L n)).map (blockEntry L hb mk)) := by
  obtain ⟨w', h', ht⟩ := insertBlocks_spec hr hC hh hm
  rw [detOut_eq h', ht]

end RsaPss.Proofs.Mach
