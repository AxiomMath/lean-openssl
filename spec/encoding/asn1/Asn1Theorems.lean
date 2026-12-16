module

public import Asn1
public import EndianTheorems
public import ByteTheorems
import all Asn1
import all Byte
import all Endian
import all Block

/-!
# ASN.1 DER: theorems and examples for `Asn1.lean`
-/

namespace Spec.Asn1

open Spec.Endian Spec.Byte

/-! ## Theorems -/

/-- `base128Values` reads back the subidentifier that `subidentifier` writes. -/
theorem base128Values_subidentifier (v : Nat) (more : List UInt8) :
    base128Values 0 (subidentifier v ++ more) = v :: base128Values 0 more := by
  have orHighMod : ∀ x : UInt8, (x ||| continuationBit).toNat % 2 ^ 7 = x.toNat % 2 ^ 7 := by
    intro x
    have := of_all_bytes
      (p := fun x => (x ||| continuationBit).toNat % 2 ^ 7 == x.toNat % 2 ^ 7)
      (by decide +kernel) x
    simpa using this
  have orHighGe : ∀ x : UInt8, 2 ^ 7 ≤ (x ||| continuationBit).toNat := by
    intro x
    have := of_all_bytes (p := fun x => decide (2 ^ 7 ≤ (x ||| continuationBit).toNat))
      (by decide +kernel) x
    simpa using this
  let value (acc : Nat) (xs : List UInt8) : Nat :=
    xs.foldl (fun a o => a * 2 ^ 7 + o.toNat % 2 ^ 7) acc
  have highPrefix : ∀ (xs more : List UInt8) (acc : Nat), (∀ x ∈ xs, 2 ^ 7 ≤ x.toNat) →
      base128Values acc (xs ++ more) = base128Values (value acc xs) more := by
    intro xs more
    induction xs with
    | nil => intro acc _; rfl
    | cons x xs ih =>
      intro acc h
      have hx := h x (by simp)
      simp only [List.cons_append, base128Values, show ¬ x.toNat < 2 ^ 7 by omega, ite_false]
      exact ih _ fun y hy => h y (by simp [hy])
  have valueMap : ∀ (xs : List UInt8) (acc : Nat),
      value acc (xs.map (· ||| continuationBit)) = value acc xs := by
    intro xs acc
    simp only [value, List.foldl_map, orHighMod]
  have valueSnoc : ∀ (xs : List UInt8) (acc : Nat) (y : UInt8),
      value acc (xs ++ [y]) = value acc xs * 2 ^ 7 + y.toNat % 2 ^ 7 := by
    intro xs acc y; simp [value, List.foldl_append]
  have valueSubidentifier : ∀ v, value 0 (subidentifier v) = v := by
    intro v
    induction v using Nat.strongRecOn with
    | _ v ih =>
      rw [subidentifier]
      split
      · have : (UInt8.ofNat v).toNat = v := by rw [UInt8.toNat_ofNat']; omega
        simp [value, this]; omega
      · rw [valueSnoc, valueMap, ih (v / 2 ^ 7) (by omega)]
        have : (UInt8.ofNat (v % 2 ^ 7)).toNat = v % 2 ^ 7 := by rw [UInt8.toNat_ofNat']; omega
        rw [this]; omega
  have readsSubidentifier : ∀ v (more : List UInt8),
      base128Values 0 (subidentifier v ++ more) =
        value 0 (subidentifier v) :: base128Values 0 more := by
    intro v more
    rw [subidentifier]
    split
    · rename_i hv
      have : (UInt8.ofNat v).toNat = v := by rw [UInt8.toNat_ofNat']; omega
      simp [base128Values, value, this, hv]; omega
    · rw [List.append_assoc, highPrefix _ _ _ (by
        simp only [List.mem_map]; rintro _ ⟨y, _, rfl⟩; exact orHighGe y), valueSnoc]
      have : (UInt8.ofNat (v % 2 ^ 7)).toNat = v % 2 ^ 7 := by rw [UInt8.toNat_ofNat']; omega
      simp [base128Values, this]; omega
  rw [readsSubidentifier, valueSubidentifier]

/-- `readTlv` reads exactly what `Tlv.encode` writes, for contents that have length octets. -/
public theorem readTlv_eq_some_iff (bs : List UInt8) (t : Tlv) (rest : List UInt8) :
    readTlv bs = some (t, rest) ↔
      t.contents.length < UInt8.size ^ maxLengthOctets ∧ bs = t.encode ++ rest := by
  have fields : ∀ (c : TagClass) (k : Bool), ∀ low < 2 ^ 5,
      classOfBits (identifierOctet c k low).toNat = c ∧
        (identifierOctet c k low).toNat.testBit 5 = k ∧
        (identifierOctet c k low).toNat % 2 ^ 5 = low := by
    intro c k; cases c <;> cases k <;> decide
  have readEncodeTag : ∀ c k n (more : List UInt8),
      readIdentifier (encodeTag c k n ++ more) = some (c, k, n, more) := by
    intro c k n more
    unfold encodeTag
    split
    · rename_i hn
      obtain ⟨h1, h2, h3⟩ := fields c k n (by simp only [highTagNumber] at hn; omega)
      simp [readIdentifier, h1, h2, h3, hn]
    · rename_i hn
      obtain ⟨h1, h2, h3⟩ := fields c k highTagNumber (by decide)
      simp [readIdentifier, h1, h2, h3, base128Values_subidentifier]
  have readEncodeLength : ∀ n (more : List UInt8), n < UInt8.size ^ maxLengthOctets →
      readLength (encodeLength n ++ more) = some (n, more) := by
    intro n more hn
    unfold encodeLength
    split
    · rename_i hs
      have h8 : (UInt8.ofNat n).toNat = n := by rw [UInt8.toNat_ofNat']; omega
      simp [readLength, h8, hs]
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
      simp only [List.cons_append, readLength, hinit]
      split
      · omega
      · simp [List.take_left' hlen, List.drop_left' hlen, hval, Nat.mod_eq_of_lt hlt]
  constructor
  · intro h
    unfold readTlv at h
    cases hi : readIdentifier bs with
    | none => simp [hi] at h
    | some p =>
      obtain ⟨c, k, n, afterTag⟩ := p
      cases hl : readLength afterTag with
      | none => simp [hi, hl] at h
      | some q =>
        obtain ⟨len, afterLength⟩ := q
        simp only [hi, hl, Option.bind_eq_bind, Option.bind_some] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rename_i hcheck
          exact ⟨hcheck.1, hcheck.2.symm⟩
        · simp at h
  · rintro ⟨hb, rfl⟩
    obtain ⟨c, k, n, contents⟩ := t
    have hi := readEncodeTag c k n (encodeLength contents.length ++ (contents ++ rest))
    have hl := readEncodeLength contents.length (contents ++ rest) hb
    simp only [Tlv.encode, List.append_assoc] at hi ⊢
    simp [readTlv, hi, hl, hb, Tlv.encode]

/-- The identifier and the length take at least one octet each. -/
theorem length_encode (t : Tlv) : t.contents.length + 2 ≤ t.encode.length := by
  have h1 : encodeTag t.tagClass t.constructed t.tagNumber ≠ [] := by
    unfold encodeTag; split <;> simp
  have h2 : encodeLength t.contents.length ≠ [] := by
    unfold encodeLength; split <;> simp
  have := List.length_pos_iff.mpr h1
  have := List.length_pos_iff.mpr h2
  simp only [Tlv.encode, List.length_append]; omega

/-- `readTlvs` reads exactly the concatenations of encodings. -/
public theorem readTlvs_eq_some_iff (bs : List UInt8) (ts : List Tlv) :
    readTlvs bs = some ts ↔
      (∀ t ∈ ts, t.contents.length < UInt8.size ^ maxLengthOctets) ∧
        bs = (ts.map Tlv.encode).flatten := by
  have empty : ∀ ts : List Tlv, [] = (ts.map Tlv.encode).flatten ↔ ts = [] := by
    intro ts
    cases ts with
    | nil => simp
    | cons t ts =>
      have := length_encode t
      simp only [List.map_cons, List.flatten_cons, List.nil_eq, List.append_eq_nil_iff,
        reduceCtorEq, iff_false, not_and]
      intro h; rw [h] at this; simp at this
  suffices h : ∀ n (bs : List UInt8) (ts : List Tlv), bs.length ≤ n →
      (readTlvs.go n bs = some ts ↔ (∀ t ∈ ts, t.contents.length < UInt8.size ^ maxLengthOctets) ∧
        bs = (ts.map Tlv.encode).flatten) from h _ bs ts (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro bs ts hle
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hle), empty]
    simp only [readTlvs.go, Option.some.injEq]
    constructor
    · rintro rfl; simp
    · rintro ⟨-, rfl⟩; rfl
  | succ n ih =>
    intro bs ts hle
    cases bs with
    | nil =>
      rw [empty]
      simp only [readTlvs.go, Option.some.injEq]
      constructor
      · rintro rfl; simp
      · rintro ⟨-, rfl⟩; rfl
    | cons b bs' =>
      simp only [readTlvs.go]
      constructor
      · intro h
        split at h
        · rename_i t r hr
          obtain ⟨hb, he⟩ := (readTlv_eq_some_iff _ _ _).mp hr
          have := length_encode t
          have hrl : r.length ≤ n := by
            have := congrArg List.length he
            simp only [List.length_append, List.length_cons] at this hle; omega
          cases hg : readTlvs.go n r with
          | none => simp [hg] at h
          | some ts' =>
            simp only [hg, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨h1, h2⟩ := (ih r ts' hrl).mp hg
            refine ⟨?_, by simp [he, h2]⟩
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hb
            · exact h1 x hx
        · simp at h
      · rintro ⟨hall, he⟩
        cases ts with
        | nil => simp at he
        | cons t ts' =>
          simp only [List.map_cons, List.flatten_cons] at he
          have hr := (readTlv_eq_some_iff (b :: bs') t _).mpr ⟨hall t (by simp), he⟩
          have := length_encode t
          have hrl : (ts'.map Tlv.encode).flatten.length ≤ n := by
            have := congrArg List.length he
            simp only [List.length_append, List.length_cons] at this hle; omega
          have hg := (ih _ ts' hrl).mpr ⟨fun x hx => hall x (by simp [hx]), rfl⟩
          simp [hr, hg]

/-- `decodeOid` reads exactly what `encodeOid` writes, for the arcs `oidArcsOk` admits. -/
public theorem decodeOid_eq_some_iff (bs : List UInt8) (arcs : List Nat) :
    decodeOid bs = some arcs ↔ oidArcsOk arcs = true ∧ encodeOid arcs = bs := by
  constructor
  · intro h
    unfold decodeOid at h
    split at h
    · dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        rename_i hcheck
        exact hcheck
      · simp at h
    · simp at h
  · rintro ⟨hok, rfl⟩
    match arcs, hok with
    | x :: y :: rest, hok =>
      have hrest : ∀ l : List Nat, base128Values 0 (l.flatMap subidentifier) = l := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => simp only [List.flatMap_cons, base128Values_subidentifier, ih]
      simp only [oidArcsOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
        at hok
      have hx : min ((x * 40 + y) / 40) 2 = x := by omega
      simp only [decodeOid, encodeOid, base128Values_subidentifier, hrest, hx,
        show x * 40 + y - 40 * x = y by omega]
      simp [oidArcsOk, hok]

/-- The value of the octets `intOctets` writes is the integer. -/
theorem intOfOctets_intOctets (i : Int) : intOfOctets (intOctets i) = i := by
  have leValueAppend : ∀ (xs : List UInt8) (a : UInt8),
      leValue (xs ++ [a]) = leValue xs + UInt8.size ^ xs.length * a.toNat := by
    intro xs a
    induction xs with
    | nil => simp [leValue]
    | cons x xs ih =>
      simp only [List.cons_append, leValue, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
      rw [Nat.mul_comm (UInt8.size ^ xs.length) UInt8.size, Nat.mul_assoc, Nat.add_assoc]
  have beValueCons : ∀ (a : UInt8) (rest : List UInt8),
      beValue (a :: rest) = a.toNat * UInt8.size ^ rest.length + beValue rest := by
    intro a rest
    simp only [beValue, List.reverse_cons, leValueAppend, List.length_reverse]
    rw [Nat.add_comm, Nat.mul_comm]
  have fits : -(2 : Int) ^ (8 * intByteLen i - 1) ≤ i ∧ i < 2 ^ (8 * intByteLen i - 1) := by
    have hbits : magnitudeBits i < 2 ^ (8 * intByteLen i - 1) := by
      by_cases hm : magnitudeBits i = 0
      · rw [hm]; exact Nat.two_pow_pos _
      · exact (Nat.log2_lt hm).mp (by unfold intByteLen; omega)
    have c : ((2 ^ (8 * intByteLen i - 1) : Nat) : Int) = (2 : Int) ^ (8 * intByteLen i - 1) := by
      rw [Int.natCast_pow]; rfl
    unfold magnitudeBits at hbits
    rw [← c]; split at hbits <;> omega
  suffices key : ∀ k, 1 ≤ k → -(2 : Int) ^ (8 * k - 1) ≤ i ∧ i < 2 ^ (8 * k - 1) →
      intOfOctets (beFixedBytes k (Fin.ofNat _ (i % (UInt8.size ^ k : Nat)).toNat)) = i from
    key _ (by unfold intByteLen; omega) fits
  intro k hk fits
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hemod : (i % ((UInt8.size ^ (n + 1) : Nat) : Int)).toNat < UInt8.size ^ (n + 1) := by
    have hp : 0 < UInt8.size ^ (n + 1) := Nat.pow_pos (by decide)
    have := Int.emod_nonneg i (b := ((UInt8.size ^ (n + 1) : Nat) : Int)) (by omega)
    have := Int.emod_lt_of_pos i (b := ((UInt8.size ^ (n + 1) : Nat) : Int)) (by omega)
    omega
  generalize hbs : beFixedBytes (n + 1) _ = bs
  have hlen : bs.length = n + 1 := by rw [← hbs, length_beFixedBytes]
  have hval : beValue bs = (i % ((UInt8.size ^ (n + 1) : Nat) : Int)).toNat := by
    rw [← hbs, beValue_beFixedBytes_ofNat, Nat.mod_eq_of_lt hemod]
  have h1 : UInt8.size ^ (n + 1) = 256 * UInt8.size ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have p1 : ((UInt8.size ^ (n + 1) : Nat) : Int) = 256 * ((UInt8.size ^ n : Nat) : Int) := by
    rw [h1, Int.natCast_mul]; rfl
  have p2 : (2 : Int) ^ (8 * (n + 1) - 1) = 128 * ((UInt8.size ^ n : Nat) : Int) := by
    have h2 : (2 : Nat) ^ (8 * (n + 1) - 1) = 128 * UInt8.size ^ n := by
      rw [show 8 * (n + 1) - 1 = 7 + 8 * n by omega, Nat.pow_add, Nat.pow_mul]
    have : ((2 ^ (8 * (n + 1) - 1) : Nat) : Int) = (2 : Int) ^ (8 * (n + 1) - 1) := by
      rw [Int.natCast_pow]; rfl
    rw [← this, h2, Int.natCast_mul]; rfl
  rw [p2] at fits
  match bs, hlen, hval with
  | a :: rest, hlen, hval =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hr := beValue_lt rest
    rw [beValueCons, hlen] at hval
    rw [hlen] at hr
    rw [intOfOctets, beValueCons, hlen, p1]
    rw [p1] at hval
    have hP : 0 < UInt8.size ^ n := Nat.pow_pos (by decide)
    have e1 : a.toNat ≤ 127 → a.toNat * UInt8.size ^ n ≤ 127 * UInt8.size ^ n :=
      fun h => Nat.mul_le_mul_right _ h
    have e2 : 128 ≤ a.toNat → 128 * UInt8.size ^ n ≤ a.toNat * UInt8.size ^ n :=
      fun h => Nat.mul_le_mul_right _ h
    have ha := a.toNat_lt
    generalize UInt8.size ^ n = P at *
    have hm : i % (256 * (P : Int)) = if 0 ≤ i then i else i + 256 * (P : Int) := by
      split
      · exact Int.emod_eq_of_lt (by assumption) (by omega)
      · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm] at hval
    split <;> split at hval <;> omega

/-! ### Building and reading TLVs -/

/-- The components of `Tlv.ofComponents` are the given ones. -/
public theorem components_ofComponents (tagClass : TagClass) (tagNumber : Nat) (ts : List Tlv)
    (h : ∀ t ∈ ts, t.contents.length < UInt8.size ^ maxLengthOctets) :
    (Tlv.ofComponents tagClass tagNumber ts).components = some ts := by
  simp only [Tlv.components, Tlv.ofComponents, ite_true]
  exact (readTlvs_eq_some_iff _ _).mpr ⟨h, rfl⟩

/-- A component's contents are shorter than its parent's. -/
public theorem hasLength_of_mem {tagClass : TagClass} {tagNumber : Nat} {ts : List Tlv}
    (h : (Tlv.ofComponents tagClass tagNumber ts).contents.length < UInt8.size ^ maxLengthOctets)
    {t : Tlv} (ht : t ∈ ts) : t.contents.length < UInt8.size ^ maxLengthOctets := by
  have hle : ∀ (l : List (List UInt8)) (x : List UInt8), x ∈ l → x.length ≤ l.flatten.length := by
    intro l x hx
    induction l with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.flatten_cons, List.length_append]
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := ih hx; omega
  have h1 := length_encode t
  have h2 := hle (ts.map Tlv.encode) t.encode (List.mem_map_of_mem ht)
  simp only [Tlv.ofComponents] at h
  omega

/-- `primitive?` reads back a primitive encoding. -/
public theorem primitive?_primitive (tagNumber : Nat) (contents : List UInt8) :
    primitive? tagNumber (Tlv.primitive tagNumber contents) = some contents := by
  simp [primitive?, Tlv.primitive]

/-- `sequence?` reads back the components of a SEQUENCE. -/
public theorem sequence?_sequence (ts : List Tlv)
    (h : ∀ t ∈ ts, t.contents.length < UInt8.size ^ maxLengthOctets) :
    sequence? (Tlv.sequence ts) = some ts := by
  simp only [sequence?, Tlv.sequence, Tlv.ofComponents, true_and, ite_true]
  exact components_ofComponents _ _ _ h

/-- `explicit?` reads back the value inside `[n] EXPLICIT`. -/
public theorem explicit?_explicit (n : Nat) (t : Tlv)
    (h : t.contents.length < UInt8.size ^ maxLengthOctets) :
    explicit? n (Tlv.explicit n t) = some t := by
  have := components_ofComponents .context n [t] (by simpa using h)
  simp only [explicit?, Tlv.explicit] at this ⊢
  simp only [Tlv.ofComponents, true_and, ite_true] at this ⊢
  rw [this]

/-- `oid?` reads back an OID that `oidArcsOk` admits. -/
public theorem oid?_oidTlv (arcs : List Nat) (h : oidArcsOk arcs = true) :
    oid? (oidTlv arcs) = some arcs := by
  simp [oid?, oidTlv, primitive?_primitive, (decodeOid_eq_some_iff _ arcs).mpr ⟨h, rfl⟩]

/-- `int?` reads back an INTEGER. -/
public theorem int?_intTlv (i : Int) : int? (intTlv i) = some i := by
  simp [int?, intTlv, primitive?_primitive, intOfOctets_intOctets]

/-- `bitString?` reads back a BIT STRING. -/
public theorem bitString?_toTlv (b : BitString) : bitString? b.toTlv = some b := by
  rcases b with ⟨⟨u, hu⟩, bytes⟩
  have hu' : u < 256 := by simp only [maxUnusedBits] at hu; omega
  have : (UInt8.ofNat u).toNat = u := by simp [Nat.mod_eq_of_lt hu']
  simp [bitString?, BitString.toTlv, primitive?_primitive, BitString.contents,
    BitString.ofContents?, this, hu]

/-- Sorting a sorted list does not change it. -/
public theorem sortLex_of_sortedLex (l : List (List UInt8)) (h : sortedLex l = true) :
    sortLex l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have htail : sortedLex xs = true := by
      cases xs with
      | nil => rfl
      | cons y ys => simp only [sortedLex, Bool.and_eq_true] at h; exact h.2
    simp only [sortLex]
    rw [ih htail]
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [sortedLex, Bool.and_eq_true] at h
      simp [insertLex, h.1]

/-- `mapM` of a reader over written values gives the values. -/
public theorem mapM_map_eq_some {α β γ : Type} (f : α → β) (g : β → Option γ) (k : α → γ) (l : List α)
    (h : ∀ x ∈ l, g (f x) = some (k x)) : (l.map f).mapM g = some (l.map k) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, h x (by simp),
      ih (fun y hy => h y (by simp [hy])), Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ## Examples -/

-- X.690 §8.1.3.4 and §8.1.3.5: L = 38 and L = 201.
example : encodeLength 38 = [0b00100110] ∧ encodeLength 201 = [0b10000001, 0b11001001] ∧
    encodeLength 0 = [0x00] ∧ encodeLength 127 = [0x7F] ∧ encodeLength 128 = [0x81, 0x80] ∧
    encodeLength 256 = [0x82, 0x01, 0x00] := by decide

-- X.690 §8.14.3: the value "Jones" of `Type1` to `Type5`.
example :
    let jones : List UInt8 := [0x4A, 0x6F, 0x6E, 0x65, 0x73]
    let type2 : Tlv := ⟨.application, false, 3, jones⟩
    (Tlv.primitive 26 jones).encode = [0x1A, 0x05, 0x4A, 0x6F, 0x6E, 0x65, 0x73] ∧
      type2.encode = [0x43, 0x05, 0x4A, 0x6F, 0x6E, 0x65, 0x73] ∧
      (Tlv.explicit 2 type2).encode = [0xA2, 0x07, 0x43, 0x05, 0x4A, 0x6F, 0x6E, 0x65, 0x73] ∧
      (Tlv.ofComponents .application 7 [type2]).encode =
        [0x67, 0x07, 0x43, 0x05, 0x4A, 0x6F, 0x6E, 0x65, 0x73] ∧
      (⟨.context, false, 2, jones⟩ : Tlv).encode = [0x82, 0x05, 0x4A, 0x6F, 0x6E, 0x65, 0x73] := by
  decide +kernel

-- X.690 §8.9.3: the value `{name "Smith", ok TRUE}`.
example :
    (Tlv.sequence [Tlv.primitive tagIa5 [0x53, 0x6D, 0x69, 0x74, 0x68],
      Tlv.primitive tagBool [booleanOctet true]]).encode =
      [0x30, 0x0A, 0x16, 0x05, 0x53, 0x6D, 0x69, 0x74, 0x68, 0x01, 0x01, 0xFF] := by
  decide +kernel

-- Tag numbers of at least 31 take more identifier octets.
example : encodeTag .application false 31 = [0x5F, 0x1F] ∧
    encodeTag .private_ true 201 = [0xFF, 0x81, 0x49] := by decide +kernel

example : readTlv [0x30, 0x03, 0x02, 0x01, 0x05, 0xAA] =
      some (⟨.universal, true, tagSequence, [0x02, 0x01, 0x05]⟩, [0xAA]) ∧
    readTlv [0x5F, 0x1F, 0x00] = some (⟨.application, false, 31, []⟩, []) := by decide +kernel
-- Not DER: the long form of a short length, a leading zero length octet, the indefinite form,
-- the initial length octet `FF₁₆` (§8.1.3.5 c)), tag 5 in the form for 31 and more, a leading
-- zero digit in a tag number (§8.1.2.4.2 c)); and truncated contents.
example : readTlv [0x05, 0x81, 0x00] = none ∧ readTlv [0x04, 0x82, 0x00, 0x01, 0xAA] = none ∧
    readTlv [0x05, 0x80] = none ∧ readTlv (0x04 :: 0xFF :: List.replicate 127 0x00) = none ∧
    readTlv [0x1F, 0x05, 0x00] = none ∧ readTlv [0x1F, 0x80, 0x1F, 0x00] = none ∧
    readTlv [0x04, 0x05, 0x01, 0x02] = none := by decide +kernel

example : readTlvs [] = some [] ∧
    readTlvs [0x05, 0x00, 0x02, 0x01, 0x07] =
      some [⟨.universal, false, tagNull, []⟩, ⟨.universal, false, tagInt, [0x07]⟩] ∧
    readTlvs [0x05, 0x00, 0x02] = none := by decide +kernel
example : Tlv.components ⟨.universal, true, tagSequence, [0x05, 0x00, 0x02, 0x01, 0x07]⟩ =
      some [⟨.universal, false, tagNull, []⟩, ⟨.universal, false, tagInt, [0x07]⟩] ∧
    Tlv.components ⟨.universal, false, tagOctetString, [0x05, 0x00]⟩ = none := by decide +kernel

example : intOctets 0 = [0x00] ∧ intOctets 127 = [0x7F] ∧ intOctets 128 = [0x00, 0x80] ∧
    intOctets (-128) = [0x80] ∧ intOctets (-129) = [0xFF, 0x7F] ∧
    intOctets 256 = [0x01, 0x00] := by decide
-- §8.3.2: `00 7F` and `FF 80` have a redundant first octet; §8.3.1: at least one octet.
example : int? (intTlv (-129)) = some (-129) ∧ int? (Tlv.primitive tagInt [0x00, 0x7F]) = none ∧
    int? (Tlv.primitive tagInt [0xFF, 0x80]) = none ∧ int? (Tlv.primitive tagInt []) = none := by
  decide

-- X.690 §8.6.4.2: `0A3B5F291CD₁₆` with 4 unused bits, and three BIT STRINGs that are not DER.
example : (BitString.toTlv ⟨4, [0x0A, 0x3B, 0x5F, 0x29, 0x1C, 0xD0]⟩).encode =
      [0x03, 0x07, 0x04, 0x0A, 0x3B, 0x5F, 0x29, 0x1C, 0xD0] ∧
    BitString.valid ⟨4, [0x0A, 0x3B, 0x5F, 0x29, 0x1C, 0xD0]⟩ = true ∧
    BitString.valid ⟨4, [0xF8]⟩ = false ∧ BitString.ofContents? [0x08, 0x00] = none ∧
    BitString.valid ⟨1, []⟩ = false := by decide

example : oidArcsOk [1, 2, 840] = true ∧ oidArcsOk [2, 999] = true ∧ oidArcsOk [3, 0] = false ∧
    oidArcsOk [1, 40] = false ∧ oidArcsOk [1] = false := by decide
-- X.690 §8.19.5: `{2 999 3}`, whose first subidentifier takes two octets, and
-- sha256WithRSAEncryption.
example : encodeOid [2, 999, 3] = [0x88, 0x37, 0x03] ∧
    decodeOid [0x88, 0x37, 0x03] = some [2, 999, 3] ∧
    encodeOid [1, 2, 840, 113549, 1, 1, 11] =
      [0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x0B] ∧
    decodeOid [0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x0B] =
      some [1, 2, 840, 113549, 1, 1, 11] := by decide +kernel
-- No octets, a final octet with bit 8 set, a subidentifier that starts with `80₁₆`.
example : decodeOid [] = none ∧ decodeOid [0x2A, 0x86] = none ∧
    decodeOid [0x2A, 0x80, 0x01] = none := by decide +kernel

-- Padded with zero octets, `01` and `01 00` are equal; otherwise the first octet that differs
-- decides.
example : paddedLe [0x01] [0x01, 0x00] = true ∧ paddedLe [0x01, 0x00] [0x01] = true ∧
    paddedLe [0x02, 0x01, 0x01] [0x02, 0x01, 0x02] = true ∧
    paddedLe [0x02, 0x01, 0x02] [0x02, 0x01, 0x01] = false ∧
    paddedLe [0x01] [0x01, 0x01] = true ∧ paddedLe [0x01, 0x01] [0x01] = false := by decide
example : sortLex [[0x02, 0x01, 0x02], [0x02, 0x01, 0x01], [0x01, 0x01, 0xFF]] =
    [[0x01, 0x01, 0xFF], [0x02, 0x01, 0x01], [0x02, 0x01, 0x02]] := by decide

end Spec.Asn1
