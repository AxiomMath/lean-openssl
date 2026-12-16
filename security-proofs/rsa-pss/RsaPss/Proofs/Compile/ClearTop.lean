module

public import Machine.Proofs.Lib
public import RsaPss.Proofs.PM
import all IntegerEncoding
import all Endian
import IntegerEncodingTheorems

@[expose] public section

namespace RsaPss.Proofs.Compile

open Machine Machine.Lib

def clearBytes (k : Nat) : List UInt8 → List UInt8
  | [] => []
  | b :: rest => UInt8.ofNat (b.toNat % 2 ^ (8 - k)) :: rest

def clearTop (dst k a tmp : Nat) : Stmt := seqs [
  .const tmp (.num 1),
  .op (tmp + 1) .take [tmp, a],
  .op (tmp + 2) .drop [tmp, a],
  .op (tmp + 3) .os2ip [tmp + 1],
  .const (tmp + 4) (.num 8),
  .op (tmp + 5) .sub [tmp + 4, k],
  .const (tmp + 6) (.num 2),
  .const (tmp + 7) (.num 512),
  powMod (tmp + 8) (tmp + 6) (tmp + 5) (tmp + 7) (tmp + 13),
  .op (tmp + 9) .mod [tmp + 3, tmp + 8],
  .op (tmp + 10) .length [tmp + 1],
  .op (tmp + 11) .i2osp [tmp + 9, tmp + 10],
  .op dst .append [tmp + 11, tmp + 2]]

theorem os2ip_nil : Spec.Modarith.os2ip [] = 0 := by
  simp [Spec.Modarith.os2ip, Spec.Endian.beValue, Spec.Endian.leValue]

theorem os2ip_single (b : UInt8) : Spec.Modarith.os2ip [b] = b.toNat := by
  simp [Spec.Modarith.os2ip, Spec.Endian.beValue, Spec.Endian.leValue]

theorem i2osp_zero_zero : Spec.Modarith.i2osp 0 0 = some [] := by
  rw [Spec.Modarith.i2osp_eq_some_iff]; exact ⟨rfl, os2ip_nil⟩

theorem i2osp_one {m : Nat} (h : m < 256) : Spec.Modarith.i2osp m 1 = some [UInt8.ofNat m] := by
  rw [Spec.Modarith.i2osp_eq_some_iff]
  refine ⟨rfl, ?_⟩
  rw [os2ip_single]
  simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem size_num_le_two {n : Nat} (h : n < 65536) : (Val.num n).size ≤ 2 :=
  size_le_of_lt (by simpa using h)

theorem os2ip_take_one_lt (B : List UInt8) : Spec.Modarith.os2ip (B.take 1) < 256 := by
  cases B with
  | nil => simp [os2ip_nil]
  | cons b r =>
    have := UInt8.toNat_lt b
    simp [os2ip_single]
    omega

theorem pow_eight_sub_lt (K : Nat) : 2 ^ (8 - K) < 512 :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 8 K)) (by norm_num)

theorem clearBytes_eq (K : Nat) (B : List UInt8) :
    ((Spec.Modarith.i2osp (Spec.Modarith.os2ip (B.take 1) % (2 ^ (8 - K) % 512))
      (B.take 1).length).getD [] ++ B.drop 1) = clearBytes K B := by
  rw [Nat.mod_eq_of_lt (pow_eight_sub_lt K)]
  cases B with
  | nil => simp [os2ip_nil, i2osp_zero_zero, clearBytes]
  | cons b r =>
    have hm : b.toNat % 2 ^ (8 - K) < 256 :=
      lt_of_le_of_lt (Nat.mod_le _ _) (by have := UInt8.toNat_lt b; omega)
    simp [os2ip_single, i2osp_one hm, clearBytes]

theorem getD_i2osp_length_le (x k : Nat) : ((Spec.Modarith.i2osp x k).getD []).length ≤ k := by
  cases h : Spec.Modarith.i2osp x k with
  | none => simp
  | some c => simp [Spec.Modarith.length_i2osp h]

macro "cstep" : tactic => `(tactic| (mstep; (try msimp)))

theorem clearTop_spec {dst k a tmp : Nat} (s : State) (hdst : dst < tmp) (hk : k < tmp)
    (ha : a < tmp) :
    Computes (clearTop dst k a tmp) tmp
      [(dst, .bytes (clearBytes (s.regs k).toNat (s.regs a).toBytes))]
      (PM.clearTopCost (s.regs k).size (s.regs a).size) s := by
  generalize hK : (s.regs k).toNat = K
  generalize hB : (s.regs a).toBytes = B
  have hBl : B.length ≤ (s.regs a).size := by
    rw [← hB]; cases s.regs a <;> simp [Val.toBytes, Val.size]
  have hsk : (Val.num (8 - K)).size ≤ 1 := size_small (by omega)
  have hsh : (Val.num (Spec.Modarith.os2ip (B.take 1))).size ≤ 1 :=
    size_small (os2ip_take_one_lt B)
  have ht1 : (B.take 1).length ≤ 1 := by simp
  unfold Computes clearTop
  cstep; cstep; cstep; cstep; cstep; cstep; cstep; cstep
  try simp only [hK, hB, toNat_num, toBytes_bytes]
  refine wp_call (List.cons_ne_nil _ _) (powMod_spec _ (dst := tmp + 8) (a := tmp + 6)
    (b := tmp + 5) (m := tmp + 7) (tmp := tmp + 13) (by omega) (by omega) (by omega) (by omega)
    (by msimp; decide)) fun s₁ h₁ => ?_
  have hr := h₁.reg
  have h8 := h₁.val
  have hc := h₁.cost
  have htab := h₁.tables
  have hio := h₁.io
  simp (disch := omega) only [State.paid_regs, State.set_regs, State.paid_tables,
    State.set_tables, State.paid_io, State.set_io, State.paid_cost, State.set_cost,
    Function.update_self, Function.update_of_ne, List.map, Op.eval, Op.price] at h8 hc htab hio
  simp only [hK, hB, toNat_num] at h8 hc
  have e1 : s₁.regs (tmp + 1) = .bytes (B.take 1) := by
    rw [hr _ (by omega) (by omega)]; msimp
  have e2 : s₁.regs (tmp + 2) = .bytes (B.drop 1) := by
    rw [hr _ (by omega) (by omega)]; msimp
  have e3 : s₁.regs (tmp + 3) = .num (Spec.Modarith.os2ip (B.take 1)) := by
    rw [hr _ (by omega) (by omega)]; msimp
  have es : ∀ q < tmp, s₁.regs q = s.regs q := fun q hq => by
    rw [hr _ (by omega) (by omega)]; msimp
  cstep; cstep; cstep; cstep
  simp only [e1, e2, e3, h8, toNat_num, toBytes_bytes]
  have hm : Spec.Modarith.os2ip (B.take 1) % (2 ^ (8 - K) % 512) < 256 :=
    lt_of_le_of_lt (Nat.mod_le _ _) (os2ip_take_one_lt B)
  have hsm := size_small hm
  have hs8 : (Val.num (2 ^ (8 - K) % 512)).size ≤ 2 := size_num_le_two (by omega)
  have hi := getD_i2osp_length_le (Spec.Modarith.os2ip (B.take 1) % (2 ^ (8 - K) % 512))
    (B.take 1).length
  have hl1 : (Val.num (B.take 1).length).size ≤ 1 := size_small (by omega)
  have hd : (B.drop 1).length ≤ (s.regs a).size := by simp; omega
  refine ⟨fun q hq hq' => ?_, by msimp; exact htab, by msimp; exact hio, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq'
    msimp
    exact es q hq
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    msimp
    exact congrArg Val.bytes (clearBytes_eq K B)
  · msimp
    simp only [linear, List.sum_cons, List.sum_nil, size_bytes, size_num_one, size_num_two,
      List.length_append] at hc ⊢
    have h8' : (Val.num 8).size = 1 := by decide
    have h512 : (Val.num 512).size = 2 := by decide
    rw [h8', h512] at hc
    have hpm : powModCost 1 (Val.num (8 - K)).size 2 ≤ 1766 := by
      unfold powModCost; generalize (Val.num (8 - K)).size = x at hsk; interval_cases x <;> norm_num
    have hy : ((Val.num (Spec.Modarith.os2ip (List.take 1 B))).size + 1) *
        ((Val.num (2 ^ (8 - K) % 512)).size + 1) ≤ 2 * 3 :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold PM.clearTopCost
    omega

end RsaPss.Proofs.Compile
