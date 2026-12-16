module

public import Block
import all Block

/-!
# Blocks and exclusive-or: theorems and examples for `Block.lean`
-/

namespace Spec.Block

/-! ## Theorems -/

variable {α : Type}

/-- Joining the blocks gives the list back. -/
public theorem flatten_chunks (n : Nat) (l : List α) (h : l.length % n = 0) :
    (chunks n l h).flatten = l := by
  have key : ∀ (k : Nat) (l : List α), l.length = k * n →
      ((List.range k).map fun i => (l.drop (i * n)).take n).flatten = l := by
    intro k
    induction k with
    | zero =>
      intro l hl
      rw [Nat.zero_mul] at hl
      simp [List.eq_nil_of_length_eq_zero hl]
    | succ k ih =>
      intro l hl
      have e := ih (l.drop n) (by rw [List.length_drop, hl, Nat.succ_mul]; omega)
      simp only [List.drop_drop] at e
      rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
      simp only [Function.comp_def, Nat.succ_mul, Nat.zero_mul, List.drop_zero]
      conv => rhs; rw [← List.take_append_drop n l]
      congr 1
      simpa [Nat.add_comm] using e
  exact key _ l (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)).symm

/-- Blocks of `n > 0` elements, joined and split again, are themselves. -/
public theorem chunks_flatten {n : Nat} (hn : 0 < n) (bs : List (List α))
    (hbs : ∀ b ∈ bs, b.length = n) (h : bs.flatten.length % n = 0) :
    chunks n bs.flatten h = bs := by
  induction bs with
  | nil => simp [chunks]
  | cons b bs ih =>
    have hb : b.length = n := hbs b (by simp)
    have h' : bs.flatten.length % n = 0 := by
      simpa [hb, Nat.add_mod_left] using h
    conv => rhs; rw [← ih (fun x hx => hbs x (by simp [hx])) h']
    simp only [chunks, List.flatten_cons, List.length_append, hb]
    rw [Nat.add_comm, Nat.add_div_right _ hn, List.range_succ_eq_map]
    simp [List.take_left' hb, Nat.succ_mul, Nat.add_comm _ n, ← List.drop_drop,
      List.drop_left' hb]

/-- `chunks` depends on its input only, not on the proof that the input is whole blocks. -/
public theorem chunks_congr {n : Nat} {l l' : List α} (hl : l = l')
    (h : l.length % n = 0) (h' : l'.length % n = 0) : chunks n l h = chunks n l' h' := by
  subst hl; rfl

/-- `chunks n l` is `l.length / n` blocks. -/
public theorem chunks_length (n : Nat) (l : List α) (h : l.length % n = 0) :
    (chunks n l h).length = l.length / n := by
  simp [chunks]

/-- Joining the blocks of `vectorChunks` gives the list back. -/
public theorem flatMap_toList_vectorChunks (n : Nat) (l : List α) (h : l.length % n = 0) :
    (vectorChunks n l h).flatMap Vector.toList = l := by
  have e : (vectorChunks n l h).map Vector.toList = chunks n l h := by
    simp [vectorChunks, List.map_map, Function.comp_def]
  rw [List.flatMap_def, e, flatten_chunks]

/-- Blocks of `n > 0` elements, joined and split again by `vectorChunks`, are themselves. -/
public theorem vectorChunks_flatMap_toList {n : Nat} (hn : 0 < n) (bs : List (Vector α n))
    (h : (bs.flatMap Vector.toList).length % n = 0) :
    vectorChunks n (bs.flatMap Vector.toList) h = bs := by
  apply (List.map_inj_right (f := Vector.toList) fun _ _ e => Vector.toList_inj.1 e).1
  have e : (vectorChunks n (bs.flatMap Vector.toList) h).map Vector.toList
      = chunks n (bs.flatMap Vector.toList) h := by
    simp [vectorChunks, List.map_map, Function.comp_def]
  rw [e]
  exact chunks_flatten hn _ (by simp) _

/-- `xorBytes` is as long as its operands. -/
public theorem length_xorBytes (a b : List UInt8) (h : a.length = b.length) :
    (xorBytes a b h).length = a.length := by
  simp [xorBytes, List.length_zipWith, h]

/-- `^^^` on vectors is core's `Vector.zipWith` of the elements' `^^^`. -/
public theorem _root_.Vector.xor_eq_zipWith {α : Type} [XorOp α] {n : Nat} (a b : Vector α n) :
    a ^^^ b = a.zipWith (· ^^^ ·) b := by
  apply Vector.toList_inj.mp
  rw [Vector.toList_zipWith]
  rfl

/-! ## Examples -/

example : chunks 2 ([1, 2, 3, 4] : List UInt8) (by decide) = [[1, 2], [3, 4]]
    ∧ chunks 0 ([] : List UInt8) (by decide) = []
    ∧ chunks 3 [true, false, true, false, false, true] (by decide)
      = [[true, false, true], [false, false, true]] := by decide

example : vectorChunks 2 ([1, 2, 3, 4] : List UInt8) (by decide) = [#v[1, 2], #v[3, 4]] := by
  decide

example : xorBytes [0x0F, 0xF0, 0xFF] [0xFF, 0xFF, 0x0F] (by decide) = [0xF0, 0x0F, 0xF0]
    ∧ (#v[0x0F, 0xF0, 0xFF] ^^^ #v[0xFF, 0xFF, 0x0F] : Vector UInt8 3) = #v[0xF0, 0x0F, 0xF0] := by
  decide +kernel

end Spec.Block
