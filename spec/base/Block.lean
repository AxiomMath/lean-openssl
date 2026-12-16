module

/-!
# Blocks and exclusive-or

Sources:
- `chunks`: the parsing of a message into blocks,
  [FIPS 180-4 §5.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=19), for any
  block size and element type
- `xorBytes`: `^^^` on `Vector` is the exclusive-or of two strings of the same length, for example
  `\xor` in [RFC 8017 §2](https://www.rfc-editor.org/rfc/rfc8017#section-2)
-/

namespace Spec.Block

variable {α : Type}

/-- Split `l`, a whole number of `n`-element blocks, into those blocks. -/
public def chunks (n : Nat) (l : List α) (_h : l.length % n = 0) : List (List α) :=
  (List.range (l.length / n)).map fun i => (l.drop (i * n)).take n

/-- Every block of `chunks n l` is `n` elements. -/
public theorem chunks_mem_length (n : Nat) (l : List α) (h : l.length % n = 0)
    (c : List α) (hc : c ∈ chunks n l h) : c.length = n := by
  simp only [chunks, List.mem_map, List.mem_range] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  have hl := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  have : (i + 1) * n ≤ l.length / n * n := Nat.mul_le_mul_right n hi
  rw [List.length_take, List.length_drop, Nat.succ_mul] at *
  omega

/-- The blocks of `chunks`, each as a `Vector`. -/
public def vectorChunks (n : Nat) (l : List α) (h : l.length % n = 0) : List (Vector α n) :=
  (chunks n l h).attach.map fun c => ⟨c.1.toArray, by simp [chunks_mem_length n l h c.1 c.2]⟩

/-- Exclusive-or of two byte strings of the same length. -/
public def xorBytes (a b : List UInt8) (_h : a.length = b.length) : List UInt8 :=
  a.zipWith (· ^^^ ·) b

/-- Exclusive-or of two vectors, element by element. -/
public instance instXorOpVector {α : Type} [XorOp α] {n : Nat} : XorOp (Vector α n) where
  xor a b := ⟨⟨a.toList.zipWith (· ^^^ ·) b.toList⟩, by simp⟩

end Spec.Block
