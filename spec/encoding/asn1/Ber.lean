module

public import Asn1
import all Asn1

/-!
# ASN.1 BER

Sources: [X.690 (02/2021)](https://www.itu.int/rec/T-REC-X.690-202102-I/en) §8, the basic
encoding rules:
- `tagNumberBound`, `readTagNumber`, `readBerIdentifier`: §8.1.2 (§8.1.2.4 for the tag numbers
  of at least 31)
- `readBerLength`: §8.1.3, the definite form (§8.1.3.3 to §8.1.3.5) and the indefinite form
  (§8.1.3.6)
- `readBerHeader`: §8.1.2 and §8.1.3
- `endOfContents`, `untilEndOfContents`, `readBerWith`, `readBer`, `readBerBy`, `berElements`:
  §8.1.1, §8.1.4 and §8.1.5
- `stringNesting`, `berStringWith`, `berString?`, `berImplicitString?`: the constructed form of
  §8.6.3 (BIT STRING), §8.7.3 (OCTET STRING) and §8.23.6 (restricted character strings)
- `berBoolean`: §8.2.2
- `BitString.ofBer?`: §8.6.2
- `stringTags`, `distinguishedWith`, `readBerDistinguished`, `componentsOf?`, `sequenceOf?`:
  §8.6.3, §8.7.3, §8.10, §8.12, §8.23.6, with the types of
  [X.680 (02/2021) §8.4, Table 1](https://www.itu.int/rec/T-REC-X.680-202102-I/en)
- `berSequence?`, `berSequenceWith?`, `berSequenceOf?`, `berSetOf?`, `berExplicit?`: §8.9, §8.10,
  §8.12 and §8.14

A TLV of the indefinite form has as contents octets the octets before its end-of-contents octets.
-/

namespace Spec.Asn1

open Spec.Endian

/-- The largest tag number plus one. -/
-- Unspecified in X.690 §8.1.2.4; OpenSSL's choice.
public def tagNumberBound : Nat := 2 ^ 31

/-- A tag number in subsequent octets (§8.1.2.4.2): the octets up to one with bit 8 clear, and the
octets after them. -/
-- OpenSSL deviates from X.690 §8.1.2.4.2 c): it accepts a first subsequent octet of `80₁₆`; and
-- from §8.1.2.2: it accepts tag numbers below 31 in this form.
def readTagNumber (bs : List UInt8) : Option (Nat × List UInt8) :=
  let leading := bs.takeWhile (2 ^ 7 ≤ ·.toNat)
  match bs.drop leading.length with
  | last :: after =>
    let tagNumber := (base128Values 0 (leading ++ [last])).headD 0
    if tagNumber < tagNumberBound then some (tagNumber, after) else none
  | [] => none

/-- The class, the form and the number of a tag, and the octets after the identifier octets. -/
def readBerIdentifier : List UInt8 → Option (TagClass × Bool × Nat × List UInt8)
  | [] => none
  | leading :: rest =>
    let tagClass := classOfBits leading.toNat
    let constructed := leading.toNat.testBit 5
    if leading.toNat % 2 ^ 5 < highTagNumber then
      some (tagClass, constructed, leading.toNat % 2 ^ 5, rest)
    else
      (readTagNumber rest).map fun (tagNumber, after) => (tagClass, constructed, tagNumber, after)

/-- The length (`none` for the indefinite form), and the octets after the length octets. -/
-- OpenSSL deviates from X.690 §8.1.3.5 c): it accepts the initial octet `FF₁₆`.
def readBerLength : List UInt8 → Option (Option Nat × List UInt8)
  | [] => none
  | initial :: rest =>
    if initial.toNat < 2 ^ 7 then some (some initial.toNat, rest)
    else if initial.toNat = 2 ^ 7 then some (none, rest)
    else
      let count := initial.toNat - 2 ^ 7
      if count ≤ rest.length then some (some (beValue (rest.take count)), rest.drop count)
      else none

/-- The class, the form and the number of the tag, and the length (`none` for the indefinite form),
of the identifier and length octets at the front of `bs`, and the octets after them. -/
public def readBerHeader (bs : List UInt8) :
    Option (TagClass × Bool × Nat × Option Nat × List UInt8) := do
  let (tagClass, constructed, tagNumber, afterTag) ← readBerIdentifier bs
  let (length, afterLength) ← readBerLength afterTag
  some (tagClass, constructed, tagNumber, length, afterLength)

/-- The end-of-contents octets (§8.1.5). -/
def endOfContents : List UInt8 := [0, 0]

/-- The octets before the end-of-contents octets, read TLV by TLV with `read`, and the octets
after them; each TLV takes an octet at least, so `steps` is `bs.length`. -/
def untilEndOfContents (read : List UInt8 → Option (Tlv × List UInt8)) :
    Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | _, 0 :: 0 :: after => some ([], after)
  | 0, _ => none
  | steps + 1, bs => do
    let (_, rest) ← read bs
    let (contents, after) ← untilEndOfContents read steps rest
    some (bs.take (bs.length - rest.length) ++ contents, after)

/-- The TLV at the front of `bs`, within `depth` levels of the indefinite form, and the octets
after it. -/
def readBerWith : Nat → List UInt8 → Option (Tlv × List UInt8)
  | 0, _ => none
  | depth + 1, bs =>
    if bs.take 2 = endOfContents then none
    else do
      let (tagClass, constructed, tagNumber, afterTag) ← readBerIdentifier bs
      match ← readBerLength afterTag with
      | (some length, afterLength) =>
        if length ≤ afterLength.length then
          some (⟨tagClass, constructed, tagNumber, afterLength.take length⟩,
            afterLength.drop length)
        else none
      | (none, afterLength) =>
        -- The indefinite form is only for the constructed form (§8.1.3.2 a)).
        if constructed then
          (untilEndOfContents (readBerWith depth) afterLength.length afterLength).map
            fun (contents, after) => (⟨tagClass, constructed, tagNumber, contents⟩, after)
        else none

/-- The TLV at the front of `bs`, and the octets after it. Each level of the indefinite form takes
two octets at least, so `bs.length` levels are enough. -/
public def readBer (bs : List UInt8) : Option (Tlv × List UInt8) := readBerWith bs.length bs

/-- The TLV at the front of `bs`, as `readBer` reads it, but of the constructed indefinite form
with its components read by `read`. -/
public def readBerBy (read : List UInt8 → Option (Tlv × List UInt8)) (bs : List UInt8) :
    Option (Tlv × List UInt8) :=
  match readBerHeader bs with
  | some (tagClass, true, tagNumber, none, afterLength) =>
    (untilEndOfContents read afterLength.length afterLength).map
      fun (contents, after) => (⟨tagClass, true, tagNumber, contents⟩, after)
  | _ => readBer bs

/-- Read consecutive elements with their original identifier, length and contents octets. -/
public def elementsWith (read : List UInt8 → Option (Tlv × List UInt8)) (bs : List UInt8) :
    Option (List (Tlv × List UInt8)) := go bs.length bs
where
  go : Nat → List UInt8 → Option (List (Tlv × List UInt8))
    | _, [] => some []
    | 0, _ :: _ => none
    | steps + 1, bs =>
      match read bs with
      | some (t, rest) => (go steps rest).map ((t, bs.take (bs.length - rest.length)) :: ·)
      | none => none

/-- The TLVs that make up all of `bs`, each with its octets. -/
public def berElements := elementsWith readBer

/-- The levels of the constructed form below a string. -/
-- Unspecified in X.690 §8.7.3; OpenSSL's choice.
def stringNesting : Nat := 5

/-- The octets of a string of `levels` levels of the constructed form: the contents octets of the
primitive form, or the octets of the components one after the other. -/
-- OpenSSL deviates from X.690 §8.6.4.1, §8.7.3.2 and §8.23.6: it accepts components of any tag,
-- and in a BIT STRING it takes the octets of all of them as the contents octets of one primitive
-- encoding.
def berStringWith : Nat → Tlv → Option (List UInt8)
  | levels, t =>
    if !t.constructed then some t.contents
    else
      match levels with
      | 0 => none
      | levels + 1 =>
        (berElements t.contents).bind fun cs =>
          (cs.mapM fun c => berStringWith levels c.1).map List.flatten

/-- The octets of a string of the universal tag `tagNumber`. -/
public def berString? (tagNumber : Nat) (t : Tlv) : Option (List UInt8) :=
  if t.tagClass = .universal ∧ t.tagNumber = tagNumber then berStringWith (stringNesting + 1) t
  else none

/-- The octets of a string under `[n] IMPLICIT`. -/
public def berImplicitString? (n : Nat) (t : Tlv) : Option (List UInt8) :=
  if t.tagClass = .context ∧ t.tagNumber = n then berStringWith (stringNesting + 1) t else none

/-- One octet, `FALSE` if it is zero. -/
public def berBoolean : List UInt8 → Option Bool
  | [octet] => some (octet ≠ 0)
  | _ => none

/-- A BIT STRING from its contents octets; the unused bits are not part of the value, so they are
zero in `bytes`. -/
public def BitString.ofBer? : List UInt8 → Option BitString
  | [] => none
  | count :: bytes =>
    if h : count.toNat < maxUnusedBits + 1 then
      -- OpenSSL deviates from X.690 §8.6.2.3: it accepts unused bits without subsequent octets,
      -- as none.
      if bytes = [] then some ⟨0, []⟩
      else
        some ⟨⟨count.toNat, h⟩, bytes.dropLast ++
          (bytes.getLast?.map fun last => last &&& UInt8.ofNat (0xFF <<< count.toNat)).toList⟩
    else none

/-- The universal types of strings (X.680 §8.4, Table 1), which have a constructed form. -/
public def stringTags : List Nat := [3, 4, 7, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30]

/-- A value read as BER in the form of its distinguished encoding, for readers of that
encoding: a constructed string as the primitive form of its octets, a BIT STRING with its unused
bits zero, and the components of any other constructed encoding in that form; `depth` bounds the
levels. -/
def distinguishedWith : Nat → Tlv → Option Tlv
  | 0, _ => none
  | depth + 1, t =>
    if t.tagClass = .universal ∧ t.tagNumber ∈ stringTags then
      (berString? t.tagNumber t).bind fun octets =>
        if t.tagNumber = tagBitString then
          (BitString.ofBer? octets).map fun b => Tlv.primitive tagBitString b.contents
        else some (Tlv.primitive t.tagNumber octets)
    else if t.constructed then
      (berElements t.contents).bind fun cs =>
        (cs.mapM (distinguishedWith depth ·.1)).map (Tlv.ofComponents t.tagClass t.tagNumber)
    else some t

/-- The value at the front of `bs`, read as BER, in the form of its distinguished encoding. -/
public def readBerDistinguished (bs : List UInt8) : Option Tlv :=
  (readBer bs).bind fun (t, _) => distinguishedWith bs.length t

/-- The components of a SEQUENCE OF or SET OF of `readBerDistinguished`, under any tag and of
either form (as `berSequenceOf?` and `berSetOf?`), in the form of their distinguished encoding. -/
public def componentsOf? (t : Tlv) : Option (List Tlv) :=
  (berElements t.contents).bind (·.mapM fun c => distinguishedWith t.contents.length c.1)

/-- The components of a SEQUENCE OF of `readBerDistinguished`, as `componentsOf?`. -/
public def sequenceOf? (t : Tlv) : Option (List Tlv) :=
  if t.tagClass = .universal ∧ t.tagNumber = tagSequence then componentsOf? t else none

/-- The components of a SEQUENCE. -/
public def berSequence? (t : Tlv) : Option (List (Tlv × List UInt8)) :=
  if t.tagClass = .universal ∧ t.tagNumber = tagSequence ∧ t.constructed then
    berElements t.contents
  else none

/-- The components of a SEQUENCE, as `berSequence?`, each read by `read`. -/
public def berSequenceWith? (read : List UInt8 → Option (Tlv × List UInt8)) (t : Tlv) :
    Option (List (Tlv × List UInt8)) :=
  if t.tagClass = .universal ∧ t.tagNumber = tagSequence ∧ t.constructed then
    elementsWith read t.contents
  else none

/-- The components of a SEQUENCE OF. -/
-- OpenSSL deviates from X.690 §8.10.1: it accepts the primitive form, with the encodings of the
-- components as contents octets.
public def berSequenceOf? (t : Tlv) : Option (List (Tlv × List UInt8)) :=
  if t.tagClass = .universal ∧ t.tagNumber = tagSequence then berElements t.contents else none

/-- The components of a SET OF, in the order received. -/
-- OpenSSL deviates from X.690 §8.12.1: it accepts the primitive form, as `berSequenceOf?`.
public def berSetOf? (t : Tlv) : Option (List (Tlv × List UInt8)) :=
  if t.tagClass = .universal ∧ t.tagNumber = tagSet then berElements t.contents else none

/-- The value inside `[n] EXPLICIT`. -/
public def berExplicit? (n : Nat) (t : Tlv) : Option (Tlv × List UInt8) :=
  if t.tagClass = .context ∧ t.tagNumber = n ∧ t.constructed then
    match berElements t.contents with
    | some [x] => some x
    | _ => none
  else none

end Spec.Asn1
