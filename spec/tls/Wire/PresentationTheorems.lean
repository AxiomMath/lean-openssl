module

public import tls.Wire.Presentation
public import EndianTheorems
import all Endian
import all tls.Wire.Presentation
import all Block
import all Notation

/-!
# The TLS presentation language: theorems and examples for `Presentation.lean`
-/

namespace Spec.Tlsext

open Spec.Endian
open Spec.Notation
open Presentation
open Codec

/-! ## Theorems -/

/-- `decode` reads exactly the encodings, and every encoding takes at least one byte. -/
public class LawfulCodec (α : Type) [Codec α] : Prop where
  decode_eq_some_iff (bs : List UInt8) (a : α) (rest : List UInt8) :
    decode bs = some (a, rest) ↔ encode a ‖ rest = bs
  encode_ne_nil (a : α) : encode a ≠ []

namespace LawfulCodec

variable {α : Type} [Codec α] [LawfulCodec α]

/-- `decodeExact` reads exactly the encodings. -/
public theorem decodeExact_eq_some_iff (bs : List UInt8) (a : α) :
    decodeExact bs = some a ↔ encode a = bs := by
  rw [decodeExact]
  constructor
  · intro h
    split at h
    · rename_i a' hd
      cases h
      simpa using (decode_eq_some_iff _ _ _).1 hd
    · cases h
  · intro h
    rw [(decode_eq_some_iff bs a []).2 (by simpa using h)]

/-- `decodeAll` reads exactly the concatenated encodings. -/
public theorem decodeAll_eq_some_iff (bs : List UInt8) (as : List α) :
    decodeAll bs = some as ↔ as.flatMap encode = bs := by
  have hnil : ∀ as : List α, as.flatMap encode = [] ↔ as = [] := by
    intro as
    cases as with
    | nil => simp
    | cons a as => simp only [List.flatMap_cons, List.append_eq_nil_iff, reduceCtorEq,
        iff_false, not_and]; exact fun h => absurd h (encode_ne_nil a)
  suffices h : ∀ n (bs : List UInt8) (as : List α), bs.length ≤ n →
      (decodeAll.go n bs = some as ↔ as.flatMap encode = bs) from h _ bs as (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro bs as hn
    cases bs with
    | nil =>
      simp only [decodeAll.go, Option.some.injEq]
      rw [hnil]; exact eq_comm
    | cons => simp at hn
  | succ n ih =>
    intro bs as hn
    cases bs with
    | nil =>
      simp only [decodeAll.go, Option.some.injEq]
      rw [hnil]; exact eq_comm
    | cons b bs =>
      simp only [decodeAll.go]
      split
      · rename_i a rest hd
        have he := (decode_eq_some_iff _ _ _).1 hd
        have hlt : rest.length ≤ n := by
          have hne := encode_ne_nil a
          have hl := congrArg List.length he
          simp only [List.length_append, List.length_cons] at hl hn
          cases hh : encode a with
          | nil => exact absurd hh hne
          | cons _ _ => rw [hh] at hl; simp only [List.length_cons] at hl; omega
        cases as with
        | nil => simp
        | cons a' as =>
          simp only [Option.map_eq_some_iff, List.flatMap_cons]
          constructor
          · intro hl
            obtain ⟨l, hl, hal⟩ := hl
            simp only [List.cons.injEq] at hal
            obtain ⟨rfl, rfl⟩ := hal
            rw [← he, (ih rest l hlt).1 hl]
          · intro h
            have h2 := (decode_eq_some_iff _ _ _).2 h
            rw [hd, Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            exact ⟨as, (ih _ as hlt).2 (List.append_cancel_left (h.trans he.symm)), rfl⟩
      · rename_i hd
        simp only [reduceCtorEq, false_iff]
        intro h
        cases as with
        | nil => simp at h
        | cons a as =>
          have := (decode_eq_some_iff _ _ _).2 h
          rw [hd] at this; cases this

/-- A structure is lawful when its fields are. -/
public theorem ofFields {β : Type} (f : β → α) (g : α → β) (gf : ∀ b, g (f b) = b)
    (fg : ∀ a, f (g a) = a) : @LawfulCodec β (Codec.ofFields f g) := by
  letI : Codec β := Codec.ofFields f g
  refine ⟨fun bs b rest => ?_, fun b => encode_ne_nil (f b)⟩
  show Option.map _ (decode (α := α) bs) = some (b, rest) ↔ encode (f b) ‖ rest = bs
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, r, hd, rfl, rfl⟩
    rw [fg]; exact (decode_eq_some_iff _ _ _).1 hd
  · intro h
    exact ⟨f b, rest, (decode_eq_some_iff _ _ _).2 h, gf b, rfl⟩

end LawfulCodec

open LawfulCodec

public instance : LawfulCodec UInt8 where
  decode_eq_some_iff bs b rest := by
    cases bs <;> simp [Codec.decode, Codec.encode, eq_comm]
  encode_ne_nil _ := List.cons_ne_nil _ _

public instance : LawfulCodec UInt16 where
  decode_eq_some_iff bs u rest := by
    show (match bs with
      | high :: low :: rest => some (UInt16.ofNat (beValue [high, low]), rest)
      | _ => none) = some (u, rest) ↔ beFixedBytes 2 ⟨u.toNat, u.toNat_lt_size⟩ ‖ rest = bs
    have hround : ∀ high low : UInt8, beFixedBytes 2
        ⟨(UInt16.ofNat (beValue [high, low])).toNat, UInt16.toNat_lt_size _⟩ = [high, low] := by
      intro high low
      have hlt := beValue_lt [high, low]
      conv => rhs; rw [← beFixedBytes_beValue [high, low]]
      exact beFixedBytes_congr rfl _ _ (by
        simp only [UInt16.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by simp only [UInt8.size, List.length] at hlt ⊢; omega))
    constructor
    · intro h
      match bs, h with
      | high :: low :: rest', h =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hround]; rfl
    · intro h
      subst h
      have hlen := length_beFixedBytes 2 ⟨u.toNat, u.toNat_lt_size⟩
      have hv : UInt16.ofNat (beValue (beFixedBytes 2 ⟨u.toNat, u.toNat_lt_size⟩)) = u := by
        rw [beValue_beFixedBytes]; exact UInt16.ofNat_toNat
      revert hlen hv
      generalize beFixedBytes 2 ⟨u.toNat, u.toNat_lt_size⟩ = e
      intro hlen hv
      match e, hlen with
      | [high, low], _ => simp only [List.cons_append, List.nil_append, hv]
  encode_ne_nil u h := by
    have := length_beFixedBytes 2 ⟨u.toNat, u.toNat_lt_size⟩
    have h' : beFixedBytes 2 ⟨u.toNat, u.toNat_lt_size⟩ = [] := h
    rw [h'] at this; cases this

public instance {n : Nat} : LawfulCodec (Vector UInt8 (n + 1)) where
  decode_eq_some_iff bs v rest := by
    show (if h : n + 1 ≤ bs.length then
        some (⟨(bs.take (n + 1)).toArray, by simp; omega⟩, bs.drop (n + 1)) else none)
      = some (v, rest) ↔ v.toList ‖ rest = bs
    constructor
    · intro h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · cases h
    · intro h
      subst h
      have hl : v.toList.length = n + 1 := by simp
      simp only [List.length_append, hl]
      rw [dite_eq_left (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, List.drop_left' hl⟩
      apply Vector.toArray_inj.mp
      simp [Vector.toList]
  encode_ne_nil v h := by
    have : v.toList.length = n + 1 := by simp
    exact absurd ((show v.toList = [] from h) ▸ this) (by simp)

/-- The length field holds the ceiling. -/
public theorem lt_pow_lengthFieldWidth (ceiling : Nat) :
    ceiling < UInt8.size ^ lengthFieldWidth ceiling := by
  induction ceiling using Nat.strongRecOn with
  | _ c ih =>
    rw [lengthFieldWidth]
    split
    · simpa
    · have h1 := ih (c / UInt8.size)
        (Nat.div_lt_self (by simp only [UInt8.size] at *; omega) (by decide))
      rw [Nat.pow_succ]
      have h3 := Nat.lt_mul_div_succ c (show 0 < UInt8.size by decide)
      generalize UInt8.size ^ lengthFieldWidth (c / UInt8.size) = p at *
      generalize UInt8.size = s at *
      have h2 : (c / s + 1) * s ≤ p * s := Nat.mul_le_mul_right _ h1
      rw [Nat.mul_comm] at h3
      omega

/-- The length field is no wider than it has to be. -/
public theorem pow_pred_lengthFieldWidth_le (ceiling : Nat) (h : UInt8.size ≤ ceiling) :
    UInt8.size ^ (lengthFieldWidth ceiling - 1) ≤ ceiling := by
  induction ceiling using Nat.strongRecOn with
  | _ c ih =>
    rw [lengthFieldWidth, ite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel]
    by_cases hc : UInt8.size ≤ c / UInt8.size
    · have h1 := ih (c / UInt8.size)
        (Nat.div_lt_self (by simp only [UInt8.size] at *; omega) (by decide)) hc
      have hw : 1 ≤ lengthFieldWidth (c / UInt8.size) := by
        rw [lengthFieldWidth]; split <;> omega
      have e : lengthFieldWidth (c / UInt8.size) = lengthFieldWidth (c / UInt8.size) - 1 + 1 := by
        omega
      rw [e, Nat.pow_succ]
      have h3 := Nat.div_mul_le_self c UInt8.size
      generalize UInt8.size ^ (lengthFieldWidth (c / UInt8.size) - 1) = p at *
      generalize UInt8.size = s at *
      have h2 : p * s ≤ c / s * s := Nat.mul_le_mul_right _ h1
      omega
    · rw [lengthFieldWidth, ite_eq_left (by omega)]
      simp only [Nat.pow_one]
      exact h

public instance {α : Type} [Codec α] [LawfulCodec α] {floor ceiling : Nat} :
    LawfulCodec (Vec α floor ceiling) where
  decode_eq_some_iff bs v rest := by
    show Vec.decode bs = some (v, rest) ↔ Vec.encode v ‖ rest = bs
    have hfit := Nat.lt_of_le_of_lt v.le_ceiling (lt_pow_lengthFieldWidth ceiling)
    have hmod : v.contents.length % UInt8.size ^ lengthFieldWidth ceiling = v.contents.length :=
      Nat.mod_eq_of_lt hfit
    have hfin : (⟨v.contents.length % UInt8.size ^ lengthFieldWidth ceiling,
        Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (UInt8.size ^ lengthFieldWidth ceiling))
        = ⟨v.contents.length, hfit⟩ := Fin.ext hmod
    constructor
    · intro h
      simp only [Vec.decode] at h
      split at h
      · rename_i hb
        split at h
        · rename_i items hd
          split at h
          · rename_i hbounds
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hc := (decodeAll_eq_some_iff _ _).1 hd
            have hlen : (bs.take (lengthFieldWidth ceiling)).length = lengthFieldWidth ceiling := by
              rw [List.length_take]; omega
            have hcl : (items.flatMap Codec.encode).length
                = beValue (bs.take (lengthFieldWidth ceiling)) := by
              rw [hc, List.length_take, List.length_drop]; omega
            unfold Vec.encode
            rw [hfin]
            unfold Vec.contents
            simp only
            have hdd : bs.drop (lengthFieldWidth ceiling + beValue (bs.take (lengthFieldWidth ceiling)))
                = (bs.drop (lengthFieldWidth ceiling)).drop
                    (beValue (bs.take (lengthFieldWidth ceiling))) := by
              first | rw [List.drop_drop] | simp [List.drop_drop, Nat.add_comm]
            rw [beFixedBytes_congr hlen.symm _ ⟨_, beValue_lt _⟩ hcl, beFixedBytes_beValue, hc,
              List.append_assoc, hdd, List.take_append_drop, List.take_append_drop]
          · cases h
        · cases h
      · cases h
    · intro h
      subst h
      unfold Vec.encode
      rw [hfin]
      have hw := length_beFixedBytes (lengthFieldWidth ceiling) ⟨v.contents.length, hfit⟩
      have e1 : (beFixedBytes (lengthFieldWidth ceiling) ⟨v.contents.length, hfit⟩
          ‖ v.contents ‖ rest).take (lengthFieldWidth ceiling)
          = beFixedBytes (lengthFieldWidth ceiling) ⟨v.contents.length, hfit⟩ := by
        rw [List.append_assoc]; exact List.take_left' hw
      have e2 : (beFixedBytes (lengthFieldWidth ceiling) ⟨v.contents.length, hfit⟩
          ‖ v.contents ‖ rest).drop (lengthFieldWidth ceiling) = v.contents ‖ rest := by
        rw [List.append_assoc]; exact List.drop_left' hw
      have hall := (decodeAll_eq_some_iff (α := α) v.contents v.items).2 rfl
      simp only [Vec.decode, e1, e2, beValue_beFixedBytes, List.take_left, hall,
        List.length_append, hw]
      rw [ite_eq_left (by omega), dite_eq_left ⟨v.floor_le, v.le_ceiling⟩]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨trivial, ?_⟩
      have hl : (beFixedBytes (lengthFieldWidth ceiling) ⟨v.contents.length, hfit⟩
          ‖ v.contents).length = lengthFieldWidth ceiling + v.contents.length := by
        rw [List.length_append, hw]
      first
        | exact List.drop_left' hl
        | (rw [← List.append_assoc]; exact List.drop_left' hl)
  encode_ne_nil v h := by
    have := congrArg List.length (show Vec.encode v = [] from h)
    simp only [Vec.encode, List.length_append, length_beFixedBytes, List.length_nil] at this
    have : 1 ≤ lengthFieldWidth ceiling := by rw [lengthFieldWidth]; split <;> omega
    omega

public instance {α β : Type} [Codec α] [LawfulCodec α] [Codec β] [LawfulCodec β] :
    LawfulCodec (α × β) where
  decode_eq_some_iff bs p rest := by
    show (do
        let (a, rest) ← decode bs
        let (b, rest) ← decode rest
        return ((a, b), rest)) = some (p, rest) ↔ (encode p.1 ‖ encode p.2) ‖ rest = bs
    constructor
    · intro h
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨⟨a, r⟩, h1, ⟨b, r'⟩, h2, h3⟩ := h
      cases h3
      rw [List.append_assoc, (decode_eq_some_iff _ _ _).1 h2, (decode_eq_some_iff _ _ _).1 h1]
    · intro h
      subst h
      rw [List.append_assoc]
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
      exact ⟨(p.1, encode p.2 ++ rest), (decode_eq_some_iff _ _ _).2 rfl,
        (p.2, rest), (decode_eq_some_iff _ _ _).2 rfl, rfl⟩
  encode_ne_nil p h := by
    have h' : encode p.1 ‖ encode p.2 = [] := h
    simp only [List.append_eq_nil_iff] at h'
    exact encode_ne_nil p.1 h'.1

/-! ## Examples -/

-- §3.4: the examples `Datum`, `mandatory` and `longer`.
example : encode (#v[1, 2, 3] : Vector UInt8 3) = [1, 2, 3]
    ∧ lengthFieldWidth 400 = 2 ∧ lengthFieldWidth 800 = 2
    ∧ decode (α := opaque<300..400>) [0, 0] = none
    ∧ decode (α := UInt16<0..800>) (0 :: 17 :: List.replicate 17 0) = none := by
  decide +kernel

-- §3.3: big-endian.
example : encode (0x0304 : UInt16) = [0x03, 0x04]
    ∧ decode (α := UInt16) [0x03, 0x04, 0xFF] = some (0x0304, [0xFF])
    ∧ decode (α := UInt16) [0x03] = none := by
  decide

-- The length field widths TLS uses: one byte up to 2^8-1, two up to 2^16-1, three up to 2^24-1.
example : lengthFieldWidth 0 = 1 ∧ lengthFieldWidth (2 ^ 8 - 1) = 1
    ∧ lengthFieldWidth (2 ^ 8) = 2 ∧ lengthFieldWidth (2 ^ 16 - 1) = 2
    ∧ lengthFieldWidth (2 ^ 16) = 3 ∧ lengthFieldWidth (2 ^ 24 - 1) = 3 := by
  decide +kernel

-- The length counts bytes, not elements.
example : encode (opaqueOf [] (by decide) : opaque<0..2^16-1>) = [0, 0]
    ∧ encode (opaqueOf [0x68, 0x32] (by decide) : opaque<1..2^8-1>) = [2, 0x68, 0x32]
    ∧ encode (⟨[0x0304, 0x0303], by decide +kernel, by decide +kernel⟩ : UInt16<2..254>)
      = [4, 0x03, 0x04, 0x03, 0x03] := by
  decide +kernel

-- Two `uint16`s are four bytes, more than `<0..3>` allows.
example : ((vectorOf? [0x0304, 0x0303] : Option (UInt16<2..254>)).map encode)
      = some [4, 0x03, 0x04, 0x03, 0x03]
    ∧ (vectorOf? [0x0304, 0x0303] : Option (UInt16<0..3>)).isNone := by
  decide +kernel

-- A length below the floor or above the ceiling, and a length past the end.
example : decode (α := opaque<1..2^8-1>) [0] = none
    ∧ decode (α := opaque<0..32>) (33 :: List.replicate 33 0) = none
    ∧ decode (α := opaque<0..2^8-1>) [2, 0] = none := by
  decide +kernel

-- A structure: its fields one after the other.
example : encode ((0x0303, 7) : UInt16 × UInt8) = [0x03, 0x03, 7] := by decide

end Spec.Tlsext
