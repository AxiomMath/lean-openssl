module

public import Endian
public import Notation

/-!
# The TLS presentation language

Sources: [RFC 9846 §3](https://www.rfc-editor.org/rfc/rfc9846#section-3)
- `Codec`, `decodeAll`, `decodeExact`: §3.1, with the vectors of §3.4
- `instCodecUInt8`, `instCodecUInt16`: [§3.3](https://www.rfc-editor.org/rfc/rfc9846#section-3.3)
- `lengthFieldWidth`, `Vec`, `opaqueOf`, `vectorOf?`: fixed-length byte vectors and the
  `opaque<floor..ceiling>` and `T<floor..ceiling>` formats,
  [§3.4](https://www.rfc-editor.org/rfc/rfc9846#section-3.4)
- `Codec.ofFields`, `instCodecProd`: `α × β` in [§3.6](https://www.rfc-editor.org/rfc/rfc9846#section-3.6)

An enumerated (§3.5) is its number (`abbrev … := UInt8` or `UInt16`). A `select` (§3.8) is read
as the bytes it takes, and then by its tag.
-/

namespace Spec.Tlsext

open Spec.Endian
open Spec.Notation

/-- The encoding of a type; `decode` also returns the bytes after the value. -/
public class Codec (α : Type) where
  encode : α → List UInt8
  decode : List UInt8 → Option (α × List UInt8)

export Codec (encode decode)

namespace Codec

variable {α : Type} [Codec α]

/-- The values of a byte string to its end; each takes at least one byte, so there are at most
`bs.length`. -/
public def decodeAll (bs : List UInt8) : Option (List α) := go bs.length bs
where
  go : Nat → List UInt8 → Option (List α)
    | _, [] => some []
    | 0, _ :: _ => none
    | n + 1, b :: bs =>
      match decode (α := α) (b :: bs) with
      | some (a, rest) => (go n rest).map (a :: ·)
      | none => none

/-- A whole byte string read as one value. -/
public def decodeExact (bs : List UInt8) : Option α :=
  match decode (α := α) bs with
  | some (a, []) => some a
  | _ => none

/-- A structure with the encoding of the tuple of its fields, in their order. -/
@[reducible] public def ofFields {β : Type} (toFields : β → α) (ofFields : α → β) : Codec β where
  encode b := encode (toFields b)
  decode bs := (decode bs).map fun (a, rest) => (ofFields a, rest)

end Codec

open Codec

/-! ## Numbers (§3.3) -/

/-- `uint8`. -/
public instance : Codec UInt8 where
  encode b := [b]
  decode
    | b :: rest => some (b, rest)
    | [] => none

/-- `uint16`: two bytes, big-endian. -/
public instance : Codec UInt16 where
  encode u := beFixedBytes 2 ⟨u.toNat, u.toNat_lt_size⟩
  decode
    | high :: low :: rest => some (UInt16.ofNat (beValue [high, low]), rest)
    | _ => none

/-! ## Vectors (§3.4) -/

/-- `opaque T[n]`: the `n` bytes. -/
public instance {n : Nat} : Codec (Vector UInt8 (n + 1)) where
  encode v := v.toList
  decode bs :=
    if h : n + 1 ≤ bs.length then
      some (⟨(bs.take (n + 1)).toArray, by simp; omega⟩, bs.drop (n + 1))
    else none

/-- The number of bytes of a vector's length field: the fewest that hold the ceiling. -/
public def lengthFieldWidth (ceiling : Nat) : Nat :=
  if ceiling < UInt8.size then 1 else lengthFieldWidth (ceiling / UInt8.size) + 1
termination_by ceiling
decreasing_by exact Nat.div_lt_self (by simp only [UInt8.size] at *; omega) (by decide)

/-- `T T'<floor..ceiling>`: elements whose encodings take `floor` to `ceiling` bytes. -/
public structure Vec (α : Type) [Codec α] (floor ceiling : Nat) where
  items : List α
  floor_le : floor ≤ (items.flatMap encode).length
  le_ceiling : (items.flatMap encode).length ≤ ceiling

namespace Vec

variable {α : Type} [Codec α] {floor ceiling : Nat}

@[ext] public theorem ext {v w : Vec α floor ceiling} (h : v.items = w.items) : v = w := by
  cases v; cases w; cases h; rfl

public instance [DecidableEq α] : DecidableEq (Vec α floor ceiling) := fun v w =>
  if h : v.items = w.items then isTrue (ext h) else isFalse (fun e => h (e ▸ rfl))

/-- The elements' encodings, one after the other. -/
public def contents (v : Vec α floor ceiling) : List UInt8 := v.items.flatMap encode

/-- The length is at most the ceiling, so the modulo does not change it. -/
public def encode (v : Vec α floor ceiling) : List UInt8 :=
  beFixedBytes (lengthFieldWidth ceiling)
      ⟨v.contents.length % UInt8.size ^ lengthFieldWidth ceiling,
        Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    ‖ v.contents

public def decode (bs : List UInt8) : Option (Vec α floor ceiling × List UInt8) :=
  let width := lengthFieldWidth ceiling
  let length := beValue (bs.take width)
  if width + length ≤ bs.length then
    match decodeAll (α := α) ((bs.drop width).take length) with
    | some items =>
      if h : floor ≤ (items.flatMap Codec.encode).length
          ∧ (items.flatMap Codec.encode).length ≤ ceiling then
        some (⟨items, h.1, h.2⟩, bs.drop (width + length))
      else none
    | none => none
  else none

end Vec

public instance {α : Type} [Codec α] {floor ceiling : Nat} : Codec (Vec α floor ceiling) where
  encode := Vec.encode
  decode := Vec.decode

namespace Presentation

/-- `opaque<floor..ceiling>`, a variable-length vector of bytes. -/
scoped macro:max "opaque<" floor:term:51 " .. " ceiling:term:51 ">" : term =>
  `(Vec UInt8 $floor $ceiling)

/-- `T<floor..ceiling>`, a variable-length vector of `T`s. -/
scoped macro:max t:term:max noWs "<" floor:term:51 " .. " ceiling:term:51 ">" : term =>
  `(Vec $t $floor $ceiling)

end Presentation

open Presentation

/-- The `opaque<floor..ceiling>` of the bytes `bs`. -/
public def opaqueOf {floor ceiling : Nat} (bs : List UInt8)
    (h : floor ≤ bs.length ∧ bs.length ≤ ceiling) : opaque<floor..ceiling> :=
  have e : bs.flatMap encode = bs := List.flatMap_singleton' bs
  ⟨bs, by rw [e]; exact h.1, by rw [e]; exact h.2⟩

/-- The vector of `items`, or `none` if the length of their encoding is not in the bounds. -/
public def vectorOf? {α : Type} [Codec α] {floor ceiling : Nat} (items : List α) :
    Option (Vec α floor ceiling) :=
  if h : floor ≤ (items.flatMap encode).length ∧ (items.flatMap encode).length ≤ ceiling then
    some ⟨items, h.1, h.2⟩
  else none

/-! ## Structures (§3.6) -/

/-- Two fields, one after the other. -/
public instance {α β : Type} [Codec α] [Codec β] : Codec (α × β) where
  encode p := encode p.1 ‖ encode p.2
  decode bs := do
    let (a, rest) ← decode bs
    let (b, rest) ← decode rest
    return ((a, b), rest)

end Spec.Tlsext
