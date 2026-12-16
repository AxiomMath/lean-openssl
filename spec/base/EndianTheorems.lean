module

public import Endian
import all Endian
import all Block

/-!
# Little- and big-endian integers, words and bits: theorems and examples for `Endian.lean`
-/

namespace Spec.Endian

/-! ## Theorems -/

/-- `leValue` reads back what `leFixedBytes` writes. -/
public theorem leValue_leFixedBytes :
    ∀ (k : Nat) (v : Fin (UInt8.size ^ k)), leValue (leFixedBytes k v) = v
  | 0, v => by
    have hv : v.val = 0 := Nat.lt_one_iff.1 v.isLt
    rw [hv]; rfl
  | k + 1, v => by
    rw [leFixedBytes, leValue, leValue_leFixedBytes k, UInt8.toNat_ofNat',
      show (2 : Nat) ^ 8 = UInt8.size from rfl, Nat.mod_mod]
    exact Nat.mod_add_div v.val UInt8.size

/-- `leValue` of `k` octets is below `UInt8.size ^ k`. -/
public theorem leValue_lt : ∀ (bs : List UInt8), leValue bs < UInt8.size ^ bs.length
  | [] => by decide
  | b :: bs => by
    have hb : b.toNat < UInt8.size := b.toNat_lt_size
    have ih := leValue_lt bs
    simp only [leValue, List.length_cons, Nat.pow_succ']
    have : UInt8.size * leValue bs + UInt8.size ≤ UInt8.size * UInt8.size ^ bs.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    omega

/-- `leFixedBytes` writes back what `leValue` reads, at the list's own width. -/
public theorem leFixedBytes_leValue :
    ∀ (bs : List UInt8), leFixedBytes bs.length ⟨leValue bs, leValue_lt bs⟩ = bs
  | [] => rfl
  | b :: rest => by
    have hb : b.toNat < UInt8.size := b.toNat_lt_size
    have hlow : (b.toNat + UInt8.size * leValue rest) % UInt8.size = b.toNat := by
      simp only [UInt8.size] at *; omega
    have hhigh : (b.toNat + UInt8.size * leValue rest) / UInt8.size = leValue rest := by
      simp only [UInt8.size] at *; omega
    show UInt8.ofNat ((b.toNat + UInt8.size * leValue rest) % UInt8.size)
        :: leFixedBytes rest.length ⟨(b.toNat + UInt8.size * leValue rest) / UInt8.size, _⟩
      = b :: rest
    rw [List.cons.injEq]
    refine ⟨by rw [hlow]; simp, ?_⟩
    have e : (⟨(b.toNat + UInt8.size * leValue rest) / UInt8.size,
          div_size_lt ⟨leValue (b :: rest), leValue_lt (b :: rest)⟩⟩
        : Fin (UInt8.size ^ rest.length)) = ⟨leValue rest, leValue_lt rest⟩ := Fin.ext hhigh
    rw [e]; exact leFixedBytes_leValue rest

/-- `leFixedBytes k` writes `k` octets. -/
public theorem length_leFixedBytes :
    ∀ (k : Nat) (v : Fin (UInt8.size ^ k)), (leFixedBytes k v).length = k
  | 0, _ => rfl
  | k + 1, v => by rw [leFixedBytes, List.length_cons, length_leFixedBytes k]

/-- `leFixedBytes` depends on the width and the value only, not on the proof of the bound. -/
public theorem leFixedBytes_congr {k k' : Nat} (hk : k = k') (v : Fin (UInt8.size ^ k))
    (v' : Fin (UInt8.size ^ k')) (hv : v.val = v'.val) :
    leFixedBytes k v = leFixedBytes k' v' := by
  subst hk; rw [Fin.ext hv]

/-- `beValue` reads back what `beFixedBytes` writes. -/
public theorem beValue_beFixedBytes (k : Nat) (v : Fin (UInt8.size ^ k)) :
    beValue (beFixedBytes k v) = v := by
  rw [beValue, beFixedBytes, List.reverse_reverse, leValue_leFixedBytes]

/-- `beValue` of `k` octets is below `UInt8.size ^ k`. -/
public theorem beValue_lt (bs : List UInt8) : beValue bs < UInt8.size ^ bs.length := by
  simpa [beValue] using leValue_lt bs.reverse

/-- `beFixedBytes` depends on the width and the value only, not on the proof of the bound. -/
public theorem beFixedBytes_congr {k k' : Nat} (hk : k = k') (v : Fin (UInt8.size ^ k))
    (v' : Fin (UInt8.size ^ k')) (hv : v.val = v'.val) :
    beFixedBytes k v = beFixedBytes k' v' := by
  rw [beFixedBytes, beFixedBytes, leFixedBytes_congr hk v v' hv]

/-- `beFixedBytes` writes back what `beValue` reads, at the list's own width. -/
public theorem beFixedBytes_beValue (bs : List UInt8) :
    beFixedBytes bs.length ⟨beValue bs, beValue_lt bs⟩ = bs := by
  rw [beFixedBytes, leFixedBytes_congr List.length_reverse.symm _
      ⟨leValue bs.reverse, leValue_lt bs.reverse⟩ rfl,
    leFixedBytes_leValue, List.reverse_reverse]

/-- A value that does not fit in `k` octets is written modulo `UInt8.size ^ k`. -/
public theorem beValue_beFixedBytes_ofNat (k n : Nat) :
    beValue (beFixedBytes k (Fin.ofNat (UInt8.size ^ k) n)) = n % UInt8.size ^ k :=
  beValue_beFixedBytes k _

/-- `beFixedBytes k` writes `k` octets. -/
public theorem length_beFixedBytes (k : Nat) (v : Fin (UInt8.size ^ k)) :
    (beFixedBytes k v).length = k := by
  rw [beFixedBytes, List.length_reverse, length_leFixedBytes]

/-- `ofBitsMSB` of `w` bits is below `2 ^ w`. -/
public theorem ofBitsMSB_lt (l : List Bool) : ofBitsMSB l < 2 ^ l.length :=
  (BitVec.ofBoolListBE l).isLt

/-- `toBitsMSB w` writes `w` bits. -/
public theorem length_toBitsMSB (w : Nat) (v : Fin (2 ^ w)) : (toBitsMSB w v).length = w := by
  simp [toBitsMSB]

/-- `ofBitsMSB` reads back what `toBitsMSB` writes. -/
public theorem ofBitsMSB_toBitsMSB (w : Nat) (v : Fin (2 ^ w)) : ofBitsMSB (toBitsMSB w v) = v := by
  have e : BitVec.ofBoolListBE (toBitsMSB w v) =
      (BitVec.ofFin v).cast (length_toBitsMSB w v).symm := by
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    have h : i < w := by simpa [toBitsMSB] using hi
    simp only [BitVec.getMsbD_ofBoolListBE, toBitsMSB, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, h]
    exact (BitVec.getMsbD_cast _ _).symm
  rw [ofBitsMSB, e]; rfl

/-- `toBitsMSB` writes back what `ofBitsMSB` reads, at the string's own width. -/
public theorem toBitsMSB_ofBitsMSB (l : List Bool) :
    toBitsMSB l.length ⟨ofBitsMSB l, ofBitsMSB_lt l⟩ = l := by
  apply List.ext_getElem (by simp [toBitsMSB])
  intro i _ _
  simp [toBitsMSB, ofBitsMSB]

/-- `toBitsMSB` depends on the width and the value only, not on the proof of the bound. -/
public theorem toBitsMSB_congr {w w' : Nat} (hw : w = w') (v : Fin (2 ^ w)) (v' : Fin (2 ^ w'))
    (hv : v.val = v'.val) : toBitsMSB w v = toBitsMSB w' v' := by
  subst hw; rw [Fin.ext hv]

/-! ## Examples -/

example : leFixedBytes 4 0x01020304 = [0x04, 0x03, 0x02, 0x01]
    ∧ leValue [0x04, 0x03, 0x02, 0x01] = 0x01020304
    ∧ beFixedBytes 4 0x01020304 = [0x01, 0x02, 0x03, 0x04]
    ∧ beValue [0x01, 0x02, 0x03, 0x04] = 0x01020304 := by decide

-- A numeric literal of type `Fin (UInt8.size ^ k)` is taken modulo `UInt8.size ^ k`.
example : leFixedBytes 1 256 = [0] := by decide

example : wordBytes32 0xDEADBEEF = #v[0xDE, 0xAD, 0xBE, 0xEF]
    ∧ leWordBytes32 0xDEADBEEF = #v[0xEF, 0xBE, 0xAD, 0xDE]
    ∧ beWords32 [0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x02, 0x03, 0x04] (by decide)
      = [0xDEADBEEF, 0x01020304]
    ∧ wordBytes64 0x0102030405060708 = #v[1, 2, 3, 4, 5, 6, 7, 8]
    ∧ beWords64 [1, 2, 3, 4, 5, 6, 7, 8] (by decide) = [0x0102030405060708]
    ∧ leWords32 [0xEF, 0xBE, 0xAD, 0xDE, 0x04, 0x03, 0x02, 0x01] (by decide)
      = [0xDEADBEEF, 0x01020304]
    := by decide

example : toBitsMSB 3 6 = [true, true, false] ∧ ofBitsMSB [true, true, false] = 6 := by decide

end Spec.Endian
