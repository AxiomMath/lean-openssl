module

public import Ber
public import Asn1Theorems
public import EndianTheorems
public import ByteTheorems
import all Asn1
import all Asn1Theorems
import all Ber
import all Endian

/-!
# ASN.1 BER: theorems and examples for `Ber.lean`

The examples are encodings of X.690 (02/2021) §8.
-/

namespace Spec.Asn1

open Spec.Endian

/-! ## Theorems -/

/-- `readBer` reads the distinguished encoding of a TLV that has length octets, a tag number below
`tagNumberBound`, and is not the end-of-contents octets. -/
public theorem readBer_encode (t : Tlv) (rest : List UInt8)
    (hl : t.contents.length < UInt8.size ^ maxLengthOctets) (hn : t.tagNumber < tagNumberBound)
    (he : t ≠ ⟨.universal, false, 0, []⟩) : readBer (t.encode ++ rest) = some (t, rest) := by
  have fields : ∀ (c : TagClass) (k : Bool), ∀ low < 2 ^ 5,
      classOfBits (identifierOctet c k low).toNat = c ∧
        (identifierOctet c k low).toNat.testBit 5 = k ∧
        (identifierOctet c k low).toNat % 2 ^ 5 = low := by
    intro c k; cases c <;> cases k <;> decide
  have split : ∀ v, ∃ xs last, subidentifier v = xs ++ [last] ∧
      (∀ x ∈ xs, 2 ^ 7 ≤ x.toNat) ∧ last.toNat < 2 ^ 7 := by
    intro v
    rw [subidentifier]
    split
    · rename_i hv
      exact ⟨[], _, rfl, by simp, by rw [UInt8.toNat_ofNat']; omega⟩
    · refine ⟨_, _, rfl, ?_, by rw [UInt8.toNat_ofNat']; omega⟩
      simp only [List.mem_map]
      rintro _ ⟨y, _, rfl⟩
      have := Spec.Byte.of_all_bytes
        (p := fun x => decide (2 ^ 7 ≤ (x ||| continuationBit).toNat)) (by decide +kernel) y
      simpa using this
  have readTag : ∀ c k n (more : List UInt8), n < tagNumberBound →
      readBerIdentifier (encodeTag c k n ++ more) = some (c, k, n, more) := by
    intro c k n more hn
    unfold encodeTag
    split
    · rename_i hs
      obtain ⟨h1, h2, h3⟩ := fields c k n (by simp only [highTagNumber] at hs; omega)
      simp [readBerIdentifier, h1, h2, h3, hs]
    · obtain ⟨h1, h2, h3⟩ := fields c k highTagNumber (by decide)
      obtain ⟨xs, last, hsplit, hxs, hlast⟩ := split n
      have hv := base128Values_subidentifier n []
      rw [hsplit] at hv
      have htake : (xs ++ last :: more).takeWhile (2 ^ 7 ≤ ·.toNat) = xs := by
        rw [List.takeWhile_append_of_pos (by simpa using hxs)]
        simp [show ¬ 2 ^ 7 ≤ last.toNat by omega]
      simp only [List.cons_append, readBerIdentifier]
      simp at hv
      rw [hsplit, List.append_assoc, List.singleton_append]
      have h3' : (identifierOctet c k highTagNumber).toNat % 32 = highTagNumber := h3
      simp [readTagNumber, htake, hv, hn, h1, h2, h3']
  have readLength : ∀ n (more : List UInt8), n < UInt8.size ^ maxLengthOctets →
      readBerLength (encodeLength n ++ more) = some (some n, more) := by
    intro n more hn
    unfold encodeLength
    split
    · rename_i hs
      have h8 : (UInt8.ofNat n).toNat = n := by rw [UInt8.toNat_ofNat']; omega
      simp [readBerLength, h8, hs]
    · rename_i hs
      have hlt : n < UInt8.size ^ octetCount n := by
        have h1 := @Nat.lt_log2_self n
        have h2 : 2 ^ (n.log2 + 1) ≤ 2 ^ (8 * octetCount n) :=
          Nat.pow_le_pow_right (by decide) (by unfold octetCount; omega)
        rw [show UInt8.size = 2 ^ 8 from rfl, ← Nat.pow_mul]
        omega
      have hc : octetCount n ≤ maxLengthOctets := by
        have h1 := Nat.log2_self_le (n := n) (by omega)
        have h2 : 2 ^ (8 * (octetCount n - 1)) ≤ 2 ^ n.log2 :=
          Nat.pow_le_pow_right (by decide) (by unfold octetCount; omega)
        rw [show UInt8.size = 2 ^ 8 from rfl, ← Nat.pow_mul] at hn
        have : 8 * (octetCount n - 1) < 8 * maxLengthOctets :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
        omega
      have hlen := length_beFixedBytes (octetCount n) (Fin.ofNat _ n)
      have hval := beValue_beFixedBytes_ofNat (octetCount n) n
      have hinit : (UInt8.ofNat (2 ^ 7 + octetCount n)).toNat = 2 ^ 7 + octetCount n := by
        simp only [maxLengthOctets] at hc; rw [UInt8.toNat_ofNat']; omega
      have hpos : 0 < octetCount n := by unfold octetCount; omega
      simp only [List.cons_append, readBerLength, hinit]
      simp [List.take_left' hlen, List.drop_left' hlen, hval, Nat.mod_eq_of_lt hlt,
        show ¬ 2 ^ 7 + octetCount n < 2 ^ 7 by omega, show octetCount n ≠ 0 by omega, hlen]
  obtain ⟨c, k, n, contents⟩ := t
  have hi := readTag c k n (encodeLength contents.length ++ (contents ++ rest)) hn
  have hlen := readLength contents.length (contents ++ rest) hl
  have hne : (Tlv.encode ⟨c, k, n, contents⟩ ++ rest).take 2 ≠ endOfContents := by
    intro h
    apply he
    have hr := (readTlv_eq_some_iff (Tlv.encode ⟨c, k, n, contents⟩ ++ rest) _ rest).mpr ⟨hl, rfl⟩
    obtain ⟨r, hr'⟩ : ∃ r, Tlv.encode ⟨c, k, n, contents⟩ ++ rest = 0 :: 0 :: r :=
      ⟨_, by rw [← List.take_append_drop 2 (Tlv.encode ⟨c, k, n, contents⟩ ++ rest), h]; rfl⟩
    have eoc : readTlv (0 :: 0 :: r) = some (⟨.universal, false, 0, []⟩, r) :=
      (readTlv_eq_some_iff _ _ _).mpr ⟨by decide, rfl⟩
    rw [hr', eoc] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    exact hr.1.symm
  have hpos : 0 < (Tlv.encode ⟨c, k, n, contents⟩ ++ rest).length := by
    have := length_encode ⟨c, k, n, contents⟩
    simp only [List.length_append]; omega
  obtain ⟨d, hd⟩ : ∃ d, (Tlv.encode ⟨c, k, n, contents⟩ ++ rest).length = d + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [readBer, hd, readBerWith]
  simp only [hne, ite_false]
  simp only [Tlv.encode, List.append_assoc] at hi ⊢
  simp [hi, hlen]

/-- `berElements` reads the concatenation of the distinguished encodings of such TLVs, each with
its octets. -/
public theorem berElements_encode (ts : List Tlv)
    (h : ∀ t ∈ ts, t.contents.length < UInt8.size ^ maxLengthOctets ∧
      t.tagNumber < tagNumberBound ∧ t ≠ ⟨.universal, false, 0, []⟩) :
    berElements (ts.map Tlv.encode).flatten = some (ts.map fun t => (t, t.encode)) := by
  suffices ∀ steps, (ts.map Tlv.encode).flatten.length ≤ steps →
      elementsWith.go readBer steps (ts.map Tlv.encode).flatten = some (ts.map fun t => (t, t.encode)) from
    this _ (Nat.le_refl _)
  induction ts with
  | nil => intro steps _; cases steps <;> rfl
  | cons t ts ih =>
    intro steps hs
    obtain ⟨hl, hn, he⟩ := h t (by simp)
    have := length_encode t
    simp only [List.map_cons, List.flatten_cons] at hs ⊢
    rw [List.length_append] at hs
    obtain ⟨steps, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
    obtain ⟨b, bs, hb⟩ : ∃ b bs, t.encode ++ (ts.map Tlv.encode).flatten = b :: bs := by
      cases hc : t.encode ++ (ts.map Tlv.encode).flatten with
      | nil =>
        have hlen := congrArg List.length hc
        simp only [List.length_append, List.length_nil] at hlen
        omega
      | cons b bs => exact ⟨b, bs, rfl⟩
    rw [hb, elementsWith.go, ← hb, readBer_encode t _ hl hn he]
    simp only [List.length_append, Nat.add_sub_cancel, List.take_left,
      ih (fun x hx => h x (by simp [hx])) steps (by omega), Option.map_some]
    all_goals simp

/-- A TLV that `readBer` reads from its distinguished encoding (`readBer_encode`). -/
@[expose] public def Readable (t : Tlv) : Prop :=
  t.contents.length < UInt8.size ^ maxLengthOctets ∧ t.tagNumber < tagNumberBound ∧
    t ≠ ⟨.universal, false, 0, []⟩

/-- `berSequence?` reads back the components of a SEQUENCE. -/
public theorem berSequence?_sequence (ts : List Tlv) (h : ∀ t ∈ ts, Readable t) :
    berSequence? (Tlv.sequence ts) = some (ts.map fun t => (t, t.encode)) := by
  simp only [berSequence?, Tlv.sequence, Tlv.ofComponents, true_and, ite_true]
  exact berElements_encode ts h

/-- `berSequenceOf?` reads back the components of a SEQUENCE OF. -/
public theorem berSequenceOf?_sequence (ts : List Tlv) (h : ∀ t ∈ ts, Readable t) :
    berSequenceOf? (Tlv.sequence ts) = some (ts.map fun t => (t, t.encode)) := by
  simp only [berSequenceOf?, Tlv.sequence, Tlv.ofComponents, true_and, ite_true]
  exact berElements_encode ts h

/-- `berSetOf?` reads back the components of a SET OF. -/
public theorem berSetOf?_setOf (ts : List Tlv) (h : ∀ t ∈ ts, Readable t) :
    berSetOf? (Tlv.setOf ts) = some (ts.map fun t => (t, t.encode)) := by
  simp only [berSetOf?, Tlv.setOf, Tlv.ofComponents, true_and, ite_true]
  exact berElements_encode ts h

/-- `berExplicit?` reads back the value inside `[n] EXPLICIT`. -/
public theorem berExplicit?_explicit (n : Nat) (t : Tlv) (h : Readable t) :
    berExplicit? n (Tlv.explicit n t) = some (t, t.encode) := by
  have := berElements_encode [t] (by simpa [Readable] using h)
  simp only [berExplicit?, Tlv.explicit, Tlv.ofComponents, true_and, ite_true] at this ⊢
  rw [this]; rfl

/-- `berString?` reads the contents octets of the primitive form. -/
public theorem berString?_primitive (n : Nat) (contents : List UInt8) :
    berString? n (Tlv.primitive n contents) = some contents := by
  simp [berString?, Tlv.primitive, berStringWith]

/-- `BitString.ofBer?` reads back a BIT STRING whose unused bits are zero. -/
public theorem BitString.ofBer?_contents (b : BitString) (hv : b.valid = true) :
    BitString.ofBer? b.contents = some b := by
  rcases b with ⟨⟨u, hu⟩, bytes⟩
  have hu' : u < 256 := by simp only [maxUnusedBits] at hu; omega
  have hn : (UInt8.ofNat u).toNat = u := by simp [Nat.mod_eq_of_lt hu']
  have mask : ∀ x : UInt8, x.toNat % 2 ^ u = 0 → x &&& UInt8.ofNat (0xFF <<< u) = x := by
    intro x hx
    have := Spec.Byte.of_all_bytes (p := fun x => (List.range 8).all fun u =>
      x.toNat % 2 ^ u != 0 || (x &&& UInt8.ofNat (0xFF <<< u)) == x) (by decide +kernel) x
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at this
    simp only [maxUnusedBits] at hu
    exact (this u (by omega)).resolve_left (by simp [hx])
  simp only [BitString.valid, bitStringOk, Bool.and_eq_true, decide_eq_true_eq] at hv
  by_cases hb : bytes = []
  · subst hb
    simp only [List.getLast?_nil, beq_iff_eq] at hv
    obtain rfl : u = 0 := hv.2
    simp [BitString.contents, BitString.ofBer?]
  simp only [BitString.contents, BitString.ofBer?, hn, hu, dite_true, hb, ite_false,
    Option.some.injEq, BitString.mk.injEq, true_and]
  cases hl : bytes.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hb
  | some last =>
    rw [hl] at hv
    simp only [beq_iff_eq] at hv
    simp only [Option.map_some, Option.toList_some, mask last hv.2]
    have hne : bytes ≠ [] := by rintro rfl; simp at hl
    obtain rfl : bytes.getLast hne = last := by simpa [List.getLast?_eq_some_getLast hne] using hl
    exact List.dropLast_concat_getLast hne

/-! ## Examples -/

/-- The definite form in the short and the long form (§8.1.3.4, §8.1.3.5), the indefinite form
(§8.1.3.6), and a tag number below 31 in subsequent octets. -/
example :
    readBer [0x04, 0x01, 0xAA] = some (⟨.universal, false, 4, [0xAA]⟩, []) ∧
    readBer [0x04, 0x81, 0x01, 0xAA] = some (⟨.universal, false, 4, [0xAA]⟩, []) ∧
    readBer [0x04, 0x82, 0x00, 0x01, 0xAA, 0x05] = some (⟨.universal, false, 4, [0xAA]⟩, [0x05]) ∧
    readBer [0x30, 0x80, 0x05, 0x00, 0x00, 0x00, 0x01] =
      some (⟨.universal, true, 16, [0x05, 0x00]⟩, [0x01]) ∧
    readBer [0x30, 0x80, 0x30, 0x80, 0x00, 0x00, 0x00, 0x00] =
      some (⟨.universal, true, 16, [0x30, 0x80, 0x00, 0x00]⟩, []) ∧
    readBer [0x1F, 0x02, 0x01, 0x05] = some (⟨.universal, false, 2, [0x05]⟩, []) ∧
    readBer [0x9F, 0x80, 0x02, 0x00] = some (⟨.context, false, 2, []⟩, []) := by
  decide +kernel

/-- The indefinite form of a primitive encoding, the end-of-contents octets, and a length beyond
the octets. -/
example :
    readBer [0x04, 0x80, 0x00, 0x00] = none ∧ readBer [0x00, 0x00] = none ∧
    readBer [0x04, 0x02, 0xAA] = none ∧ readBer [0x30, 0x80, 0x05, 0x00] = none := by
  decide +kernel

/-- A constructed OCTET STRING (§8.7.3), a BIT STRING with unused bits set, and a BOOLEAN. -/
example :
    berString? 4
        ⟨.universal, true, 4, [0x04, 0x01, 0xAA, 0x24, 0x80, 0x04, 0x01, 0xBB, 0x00, 0x00]⟩ =
      some [0xAA, 0xBB] ∧
    BitString.ofBer? [0x01, 0xAA, 0xFF] = some ⟨1, [0xAA, 0xFE]⟩ ∧
    BitString.ofBer? [0x07] = some ⟨0, []⟩ ∧
    berBoolean [0x01] = some true ∧ berBoolean [0x00] = some false := by
  decide +kernel

end Spec.Asn1
