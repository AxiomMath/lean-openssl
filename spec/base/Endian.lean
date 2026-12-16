module

public import Block

/-!
# Little- and big-endian integers, words and bits

Sources:
- `leFixedBytes`, `leValue`: little-endian octet strings, for example `decodeLittleEndian` in
  [RFC 7748 §5](https://www.rfc-editor.org/rfc/rfc7748#section-5)
- `leWords32`: little-endian 32-bit words, for example the words of a block in
  [RFC 1321 §3.4](https://www.rfc-editor.org/rfc/rfc1321#section-3.4) and the key and nonce
  words of [RFC 8439 §2.3](https://www.rfc-editor.org/rfc/rfc8439#section-2.3)
- `leWordBytes32`: the octets of a little-endian 32-bit word, for example the output of
  [RFC 1321 §3.5](https://www.rfc-editor.org/rfc/rfc1321#section-3.5)
- `beFixedBytes`, `beValue`: big-endian octet strings, most significant octet first, as in
  [RFC 8017 §4](https://www.rfc-editor.org/rfc/rfc8017#section-4)
- `wordBytes32`, `wordBytes64`, `beWords32`, `beWords64`: the big-endian words of
  [FIPS 180-4 §3.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=12)
- `ofBitsMSB`, `toBitsMSB`: a bit string, most significant bit first, as read in
  [RFC 4648 §4](https://www.rfc-editor.org/rfc/rfc4648#section-4)

The encoders take a value of `Fin (UInt8.size ^ k)` (or `Fin (2 ^ w)`), so they never drop
digits.
-/

namespace Spec.Endian

/-- A value of `k + 1` octets without its lowest octet fits in `k` octets. -/
public theorem div_size_lt {k : Nat} (v : Fin (UInt8.size ^ (k + 1))) :
    v.val / UInt8.size < UInt8.size ^ k :=
  (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [← Nat.pow_succ]; exact v.isLt)

/-- The `k` octets of `v`, least significant first. -/
public def leFixedBytes : (k : Nat) → Fin (UInt8.size ^ k) → List UInt8
  | 0, _ => []
  | k + 1, v =>
    UInt8.ofNat (v.val % UInt8.size) :: leFixedBytes k ⟨v.val / UInt8.size, div_size_lt v⟩

/-- The value of an octet string, least significant octet first. -/
public def leValue : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + UInt8.size * leValue rest

/-- The `k` octets of `v`, most significant first. -/
public def beFixedBytes (k : Nat) (v : Fin (UInt8.size ^ k)) : List UInt8 :=
  (leFixedBytes k v).reverse

/-- The value of an octet string, most significant octet first. -/
public def beValue (bs : List UInt8) : Nat := leValue bs.reverse

/-- The four octets of a 32-bit word, most significant first. -/
public def wordBytes32 (w : UInt32) : Vector UInt8 4 :=
  ⟨(beFixedBytes 4 ⟨w.toNat, w.toNat_lt_size⟩).toArray, by simp [beFixedBytes, leFixedBytes]⟩

/-- The eight octets of a 64-bit word, most significant first. -/
public def wordBytes64 (w : UInt64) : Vector UInt8 8 :=
  ⟨(beFixedBytes 8 ⟨w.toNat, w.toNat_lt_size⟩).toArray, by simp [beFixedBytes, leFixedBytes]⟩

/-- The four octets of a 32-bit word, least significant first. -/
public def leWordBytes32 (w : UInt32) : Vector UInt8 4 :=
  ⟨(leFixedBytes 4 ⟨w.toNat, w.toNat_lt_size⟩).toArray, by simp [leFixedBytes]⟩

/-- The 32-bit words of `bs`, a whole number of words, most significant octet first. -/
public def beWords32 (bs : List UInt8) (h : bs.length % 4 = 0) : List UInt32 :=
  (Spec.Block.chunks 4 bs h).map fun w => UInt32.ofNat (beValue w)

/-- The 64-bit words of `bs`, a whole number of words, most significant octet first. -/
public def beWords64 (bs : List UInt8) (h : bs.length % 8 = 0) : List UInt64 :=
  (Spec.Block.chunks 8 bs h).map fun w => UInt64.ofNat (beValue w)

/-- The 32-bit words of `bs`, a whole number of words, least significant octet first. -/
public def leWords32 (bs : List UInt8) (h : bs.length % 4 = 0) : List UInt32 :=
  (Spec.Block.chunks 4 bs h).map fun w => UInt32.ofNat (leValue w)

/-- The value of a bit string, most significant bit first (core's `BitVec.ofBoolListBE`). -/
public def ofBitsMSB (g : List Bool) : Nat := (BitVec.ofBoolListBE g).toNat

/-- The `w` bits of `v`, most significant first (core's `BitVec.getMsbD`). -/
public def toBitsMSB (w : Nat) (v : Fin (2 ^ w)) : List Bool :=
  List.ofFn fun i : Fin w => (BitVec.ofFin v).getMsbD i

end Spec.Endian
