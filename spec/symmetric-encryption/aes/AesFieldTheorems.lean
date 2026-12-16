module

public import Byte
public import ByteTheorems
public import Aes
import all Aes
import all Byte

/-!
# GF(2⁸): the field laws of `mul`, its inverses and Table 4

A check on every byte runs one row of 16 bytes at a time, to bound the kernel's memory.
-/

namespace Spec.Aes

open Spec.Byte (allBytes of_all_bytes)

set_option maxRecDepth 8000000
set_option maxHeartbeats 2000000000

/-- The eight bytes with one bit set: a basis of the bytes under XOR. -/
@[expose] public def basisBytes : List UInt8 := [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80]

private theorem byte_decomp_table :
    (allBytes.all fun a => a == (basisBytes.map (a &&& ·)).foldl (· ^^^ ·) 0
      && basisBytes.all fun e => (a &&& e == 0) || (a &&& e == e)) = true := by
  decide +kernel

/-- A XOR-linear map on bytes that is zero on the basis is zero. -/
theorem linear_eq_zero (f : UInt8 → UInt8) (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hb : ∀ e ∈ basisBytes, f e = 0) (a : UInt8) : f a = 0 := by
  have f0 : f 0 = 0 := by
    have := hf 0 0
    rwa [UInt8.xor_self, UInt8.xor_self] at this
  have hfold : ∀ (l : List UInt8) (acc : UInt8), (∀ x ∈ l, f x = 0) →
      f (l.foldl (· ^^^ ·) acc) = f acc := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons x l ih =>
      intro acc h
      rw [List.foldl_cons, ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)), hf,
        h x List.mem_cons_self, UInt8.xor_zero]
  have hd := of_all_bytes byte_decomp_table a
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hd
  rw [hd.1, hfold _ _ ?_, f0]
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  rcases hd.2 e he with h | h <;> rw [h]
  · exact f0
  · exact hb e he

/-- Row `hi` of the 16 × 16 byte table. -/
@[expose]
public def byteRow (hi : Nat) : List UInt8 := (List.range 16).map fun lo => UInt8.ofNat (16 * hi + lo)

/-- A check on every byte, one row at a time. -/
theorem all_bytes_of_rows {p : UInt8 → Bool} (h : ∀ hi < 16, (byteRow hi).all p = true) :
    allBytes.all p = true := by
  refine List.all_eq_true.2 fun b _ => List.all_eq_true.1 (h (b.toNat / 16) ?_) b ?_
  · have := b.toNat_lt
    omega
  · refine List.mem_map.2 ⟨b.toNat % 16, List.mem_range.2 (Nat.mod_lt _ (by decide)), ?_⟩
    rw [Nat.div_add_mod]
    exact UInt8.ofNat_toNat

end Spec.Aes

/-!
## The field laws

Associativity has 16.7 million cases, so it is proved from distributivity and the 512 triples
of basis bytes.
-/

namespace Spec.Aes

open Spec.Byte (allBytes of_all_bytes)
open Spec.Notation

set_option maxRecDepth 8000000
set_option maxHeartbeats 2000000000

/-- The middle two operands of a XOR of four bytes swap places. -/
theorem xor_swap (w x y z : UInt8) : (w ^^^ x) ^^^ (y ^^^ z) = (w ^^^ y) ^^^ (x ^^^ z) := by
  rw [UInt8.xor_assoc, ← UInt8.xor_assoc x, UInt8.xor_comm x y, UInt8.xor_assoc y,
    ← UInt8.xor_assoc w]

/-- `x ⊕ y = 0` only if `x = y`. -/
theorem eq_of_xor_eq_zero {x y : UInt8} (h : x ^^^ y = 0) : x = y := by
  have : x ^^^ y ^^^ y = y := by rw [h, UInt8.zero_xor]
  rwa [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero] at this

/-- `a ∙ (c ⊕ d) = a ∙ c ⊕ a ∙ d`. -/
public theorem mul_xor_right (a c d : UInt8) : (a ∙ (c ⊕ d)) = (a ∙ c ⊕ a ∙ d) := by
  have : ∀ (l : List Nat) (s t : UInt8),
      l.foldl (fun sum i => if bit (c ⊕ d) i then sum ⊕ Nat.repeat xtimes i a else sum)
          (s ⊕ t) =
        (l.foldl (fun sum i => if bit c i then sum ⊕ Nat.repeat xtimes i a else sum) s ⊕
          l.foldl (fun sum i => if bit d i then sum ⊕ Nat.repeat xtimes i a else sum) t) := by
    intro l
    induction l with
    | nil => intro s t; rfl
    | cons i l ih =>
      intro s t
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      simp only [bit, UInt8.toNat_xor, Nat.testBit_xor]
      rcases Bool.eq_false_or_eq_true (c.toNat.testBit i) with hc | hc <;>
        rcases Bool.eq_false_or_eq_true (d.toNat.testBit i) with hd | hd <;>
        simp only [hc, hd, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_false, ite_true] <;>
        first
        | rfl
        | (rw [UInt8.xor_assoc]; done)
        | (rw [UInt8.xor_assoc, UInt8.xor_comm t, ← UInt8.xor_assoc]; done)
        | rw [UInt8.xor_assoc s, ← UInt8.xor_assoc (Nat.repeat xtimes i a) t,
            UInt8.xor_comm (Nat.repeat xtimes i a) t, UInt8.xor_assoc t, UInt8.xor_self,
            UInt8.xor_zero]
  have h := this (List.range 8) 0 0
  rw [UInt8.xor_zero] at h
  exact h

private theorem mul_one_table : (allBytes.all fun a => mul a 1 == a) = true := by
  decide +kernel

/-- `{01}` is the identity. -/
public theorem mul_one (a : UInt8) : a ∙ 0x01 = a := by
  simpa using of_all_bytes mul_one_table a

/-- One `decide +kernel` per row, to bound the kernel's memory. -/
private theorem mul_comm_rows : ∀ hi < 16,
    ((byteRow hi).all fun a => allBytes.all fun b => mul a b == mul b a) = true := by
  intro hi h
  iterate 16 (rcases hi with _ | hi; · decide +kernel)
  omega

private theorem mul_comm_table :
    (allBytes.all fun a => allBytes.all fun b => mul a b == mul b a) = true :=
  all_bytes_of_rows mul_comm_rows

/-- `a ∙ b = b ∙ a`. -/
public theorem mul_comm (a b : UInt8) : a ∙ b = b ∙ a := by
  simpa using of_all_bytes (of_all_bytes mul_comm_table a) b

/-! ### Distributivity -/

/-- `(a ⊕ b) ∙ c = a ∙ c ⊕ b ∙ c`. -/
theorem mul_xor_left (a b c : UInt8) : ((a ⊕ b) ∙ c) = (a ∙ c ⊕ b ∙ c) := by
  rw [mul_comm, mul_xor_right, mul_comm c, mul_comm c]

/-! ### Associativity -/

private theorem mul_assoc_basis :
    (basisBytes.all fun x => basisBytes.all fun y => basisBytes.all fun z =>
      mul (mul x y) z == mul x (mul y z)) = true := by  decide +kernel

/-- `(a ∙ b) ∙ c = a ∙ (b ∙ c)`: the difference is XOR-linear in each argument. -/
public theorem mul_assoc (a b c : UInt8) : a ∙ b ∙ c = a ∙ (b ∙ c) := by
  have hbasis := mul_assoc_basis
  simp only [List.all_eq_true, beq_iff_eq] at hbasis
  have step3 : ∀ x ∈ basisBytes, ∀ y ∈ basisBytes, ∀ c,
      mul (mul x y) c ^^^ mul x (mul y c) = 0 := fun x hx y hy =>
    linear_eq_zero (fun c => mul (mul x y) c ^^^ mul x (mul y c))
      (fun u v => by simp only [mul_xor_right]; exact xor_swap ..)
      (fun z hz => by rw [hbasis x hx y hy z hz, UInt8.xor_self])
  have step2 : ∀ x ∈ basisBytes, ∀ b c,
      mul (mul x b) c ^^^ mul x (mul b c) = 0 := fun x hx b c =>
    linear_eq_zero (fun b => mul (mul x b) c ^^^ mul x (mul b c))
      (fun u v => by simp only [mul_xor_right, mul_xor_left]; exact xor_swap ..)
      (fun y hy => step3 x hx y hy c) b
  exact eq_of_xor_eq_zero <|
    linear_eq_zero (fun a => mul (mul a b) c ^^^ mul a (mul b c))
      (fun u v => by simp only [mul_xor_left]; exact xor_swap ..)
      (fun x hx => step2 x hx b c) a

end Spec.Aes

/-! ## Inverses, and Table 4 -/

namespace Spec.Aes

open Spec.Byte (allBytes of_all_bytes)

set_option maxRecDepth 8000000
set_option maxHeartbeats 2000000000

/-- One `decide +kernel` per row, to bound the kernel's memory. -/
private theorem inverse_rows : ∀ hi < 16,
    ((byteRow hi).all fun b =>
      let b' := if b = 0 then 0 else Nat.repeat (· ∙ b) 254 1
      (b == 0 || b ∙ b' == 1) &&
        (List.range 8).all fun i =>
          bit (sbox b) i == (bit b' i ^^ bit b' ((i + 4) % 8) ^^ bit b' ((i + 5) % 8) ^^
            bit b' ((i + 6) % 8) ^^ bit b' ((i + 7) % 8) ^^ bit 0x63 i)) = true := by
  intro hi h
  iterate 16 (rcases hi with _ | hi; · decide +kernel)
  omega

/-- §4.4: every non-zero byte `b` has a multiplicative inverse, `b²⁵⁴`. -/
public theorem mul_pow254 (b : UInt8) (h : b ≠ 0) : b ∙ Nat.repeat (· ∙ b) 254 1 = 0x01 := by
  have := of_all_bytes (all_bytes_of_rows inverse_rows) b
  simp only [h, ite_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, false_or] at this
  exact this.1

/-- §5.1.1: Table 4 is `SBOX()`, the affine transformation (Eq. 5.3) of the inverse. -/
public theorem sbox_eq_affine (b : UInt8) (i : Nat) (hi : i < 8) :
    let b' := if b = 0 then 0 else Nat.repeat (· ∙ b) 254 1
    bit (sbox b) i = (bit b' i ^^ bit b' ((i + 4) % 8) ^^ bit b' ((i + 5) % 8) ^^
      bit b' ((i + 6) % 8) ^^ bit b' ((i + 7) % 8) ^^ bit 0x63 i) := by
  have := of_all_bytes (all_bytes_of_rows inverse_rows) b
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact this.2 i hi

end Spec.Aes
