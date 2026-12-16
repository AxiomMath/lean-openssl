module

public import Byte
public import Endian

/-!
# ASN.1 DER

Sources: [X.690 (02/2021)][X.690] and
[X.680 (02/2021)][X.680]:
- `TagClass`, `classBits`, `classOfBits`: [X.690] §8.1.2.2, Table 1
- `tagBool` … `tagBmp`: [X.680] §8.4, Table 1
- `Tlv`, `Tlv.encode`, `readTlv`: [X.690] §8.1.1, with the definite form of the length (§10.1)
- `encodeTag`, `subidentifier`: [X.690] §8.1.2 (§8.1.2.4.2 for the subidentifier)
- `encodeLength`: [X.690] §8.1.3, with the fewest octets (§10.1)
- `readTlvs`, `Tlv.components`: [X.690] §8.9.2, §8.10.2, §8.11.2, §8.12.2
- `booleanOctet`: [X.690] §8.2 and §11.1
- `intOctets`, `intOfOctets`, `int?`, `nonNegativeIntegerValue?`: [X.690] §8.3
- `bitStringOk`, `BitString`: [X.690] §8.6.2 and §11.2.1
- `oidArcsOk`, `encodeOid`, `decodeOid`: [X.690] §8.19 (`oidArcsOk`: the NOTE of §8.19.4)
- `Tlv.ofComponents`, `Tlv.sequence`, `Tlv.setOf`, `Tlv.explicit`, `BitString.implicit`:
  [X.690] §8.9.2, §8.10.2, §8.12.2, §8.14.3 and §8.14.4
- `optionalComponent`: [X.690] §8.9.3
- `paddedLe`, `sortLex`, `sortedLex`: [X.690] §11.6

A decoder reads a candidate and accepts it only if encoding it gives back its input. The contents
octets of an OCTET STRING are the octets ([X.690] §8.7), and those of a NULL are none (§8.8.2).

[X.690]: https://www.itu.int/rec/T-REC-X.690-202102-I/en
[X.680]: https://www.itu.int/rec/T-REC-X.680-202102-I/en
-/

namespace Spec.Asn1

open Spec.Endian Spec.Byte

public inductive TagClass where
  | universal
  | application
  | context
  | private_
  deriving BEq, Repr, @[expose] DecidableEq, Inhabited

/-- Bits 8 and 7 of an identifier octet. -/
def classBits : TagClass → Nat
  | .universal => 0b00000000
  | .application => 0b01000000
  | .context => 0b10000000
  | .private_ => 0b11000000

def classOfBits (b : Nat) : TagClass :=
  match b >>> 6 with
  | 0 => .universal
  | 1 => .application
  | 2 => .context
  | _ => .private_

/-- Universal tag numbers. -/
public def tagBool : Nat := 0x01
public def tagInt : Nat := 0x02
def tagBitString : Nat := 0x03
public def tagOctetString : Nat := 0x04
public def tagNull : Nat := 0x05
public def tagOid : Nat := 0x06
public def tagUtf8 : Nat := 0x0C
public def tagSequence : Nat := 0x10
public def tagSet : Nat := 0x11
public def tagPrintable : Nat := 0x13
public def tagTeletex : Nat := 0x14
public def tagIa5 : Nat := 0x16
public def tagUniversalString : Nat := 0x1C
public def tagBmp : Nat := 0x1E

/-- One encoding: the class, the form (primitive or constructed) and the number of its tag, and
its contents octets. -/
public structure Tlv where
  tagClass : TagClass
  constructed : Bool
  tagNumber : Nat
  contents : List UInt8
  deriving @[expose] DecidableEq, Repr, Inhabited

/-! ### Encoding -/

/-- The number of octets of the shortest big-endian form of `n`. -/
def octetCount (n : Nat) : Nat := n.log2 / 8 + 1

/-- Bits 7 to 1 of the initial octet count the subsequent octets, and the count `2⁷ − 1` is
not used (§8.1.3.5 c)). -/
public def maxLengthOctets : Nat := 2 ^ 7 - 2

/-- The length octets of `n < 256 ^ maxLengthOctets`. -/
public def encodeLength (n : Nat) : List UInt8 :=
  if n < 2 ^ 7 then [UInt8.ofNat n]
  else UInt8.ofNat (2 ^ 7 + octetCount n) :: beFixedBytes (octetCount n) (Fin.ofNat _ n)

/-- Bit 8 of an octet: set on every octet of a subidentifier but the last. -/
public def continuationBit : UInt8 := 2 ^ 7

/-- The base-128 digits of `v`, most significant first. -/
public def subidentifier (v : Nat) : List UInt8 :=
  if v < 2 ^ 7 then [UInt8.ofNat v]
  else (subidentifier (v / 2 ^ 7)).map (· ||| continuationBit) ++ [UInt8.ofNat (v % 2 ^ 7)]

/-- Bits 5 to 1 all one (§8.1.2.4.1 c)): the leading octet of a tag number of at least 31. -/
def highTagNumber : Nat := 2 ^ 5 - 1

/-- Bit 6 of an identifier octet (§8.1.2.5). -/
def constructedBit : Nat := 2 ^ 5

def identifierOctet (tagClass : TagClass) (constructed : Bool) (low : Nat) : UInt8 :=
  UInt8.ofNat (classBits tagClass + (if constructed then constructedBit else 0) + low)

def encodeTag (tagClass : TagClass) (constructed : Bool) (tagNumber : Nat) : List UInt8 :=
  if tagNumber < highTagNumber then [identifierOctet tagClass constructed tagNumber]
  else identifierOctet tagClass constructed highTagNumber :: subidentifier tagNumber

/-- The identifier, length and contents octets. -/
public def Tlv.encode (t : Tlv) : List UInt8 :=
  encodeTag t.tagClass t.constructed t.tagNumber ++ encodeLength t.contents.length ++ t.contents

/-! ### Decoding -/

/-- The base-128 numbers in `bs`, each up to an octet with bit 8 clear; `acc` is the number read so
far. -/
public def base128Values (acc : Nat) : List UInt8 → List Nat
  | [] => []
  | octet :: rest =>
    if octet.toNat < 2 ^ 7 then (acc * 2 ^ 7 + octet.toNat) :: base128Values 0 rest
    else base128Values (acc * 2 ^ 7 + octet.toNat % 2 ^ 7) rest

/-- A candidate tag: the class, the form and the number, and the octets after the identifier
octets. -/
def readIdentifier : List UInt8 → Option (TagClass × Bool × Nat × List UInt8)
  | [] => none
  | leading :: rest =>
    let tagClass := classOfBits leading.toNat
    let constructed := leading.toNat.testBit 5
    if leading.toNat % 2 ^ 5 < highTagNumber then
      some (tagClass, constructed, leading.toNat % 2 ^ 5, rest)
    else
      let tagNumber := (base128Values 0 rest).headD 0
      some (tagClass, constructed, tagNumber, rest.drop (subidentifier tagNumber).length)

/-- A candidate length, and the octets after the length octets. -/
def readLength : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | initial :: rest =>
    if initial.toNat < 2 ^ 7 then some (initial.toNat, rest)
    else some (beValue (rest.take (initial.toNat - 2 ^ 7)), rest.drop (initial.toNat - 2 ^ 7))

/-- The TLV at the front of `bs`, and the octets after it. -/
public def readTlv (bs : List UInt8) : Option (Tlv × List UInt8) := do
  let (tagClass, constructed, tagNumber, afterTag) ← readIdentifier bs
  let (length, afterLength) ← readLength afterTag
  let t : Tlv := ⟨tagClass, constructed, tagNumber, afterLength.take length⟩
  let rest := afterLength.drop length
  if t.contents.length < UInt8.size ^ maxLengthOctets ∧ t.encode ++ rest = bs then some (t, rest)
  else none

/-- The TLVs that make up all of `bs`: a TLV takes at least one octet, so `bs.length` steps
are enough. -/
public def readTlvs (bs : List UInt8) : Option (List Tlv) := go bs.length bs
where
  go : Nat → List UInt8 → Option (List Tlv)
    | _, [] => some []
    | 0, _ :: _ => none
    | steps + 1, bs =>
      match readTlv bs with
      | some (t, rest) => (go steps rest).map (t :: ·)
      | none => none

/-- The components of a constructed TLV. -/
public def Tlv.components (t : Tlv) : Option (List Tlv) :=
  if t.constructed then readTlvs t.contents else none

/-! ### BOOLEAN -/

public def booleanOctet : Bool → UInt8
  | false => 0b00000000
  | true => 0b11111111

/-! ### INTEGER -/

/-- The bits of `i` below its sign bit, inverted when `i` is negative. -/
def magnitudeBits (i : Int) : Nat := if i < 0 then (-(i + 1)).toNat else i.toNat

/-- The number of contents octets: the bits of `magnitudeBits i` and a sign bit, in whole
octets. -/
public def intByteLen (i : Int) : Nat := ((magnitudeBits i).log2 + 1) / 8 + 1

/-- The `intByteLen i` octet two's complement form of `i`. -/
public def intOctets (i : Int) : List UInt8 :=
  beFixedBytes (intByteLen i) (Fin.ofNat _ (i % (UInt8.size ^ intByteLen i : Nat)).toNat)

/-- The value of two's complement octets. -/
public def intOfOctets : List UInt8 → Int
  | [] => 0
  | first :: rest =>
    if first.toNat < 2 ^ 7 then beValue (first :: rest)
    else (beValue (first :: rest) : Int) - ((UInt8.size ^ (rest.length + 1) : Nat) : Int)

/-! ### BIT STRING -/

public def maxUnusedBits : Nat := 7

/-- The contents octets `unused :: bytes` of a BIT STRING: at most 7 unused bits, none without
subsequent octets, and the unused bits of the final octet zero. -/
def bitStringOk (unused : Nat) (bytes : List UInt8) : Bool :=
  decide (unused ≤ maxUnusedBits) &&
    match bytes.getLast? with
    | none => unused == 0
    | some last => last.toNat % 2 ^ unused == 0

/-! ### OBJECT IDENTIFIER -/

/-- At least two arcs, the first at most 2, and the second at most 39 below the first arcs 0
and 1. -/
public def oidArcsOk : List Nat → Bool
  | x :: y :: _ => x ≤ 2 && (x == 2 || y ≤ 39)
  | _ => false

/-- The subidentifier `X * 40 + Y` of the first two arcs, then one for each further arc. -/
public def encodeOid : List Nat → List UInt8
  | x :: y :: rest => subidentifier (x * 40 + y) ++ rest.flatMap subidentifier
  | _ => []

/-- The arcs that `bs` encodes. -/
public def decodeOid (bs : List UInt8) : Option (List Nat) :=
  match base128Values 0 bs with
  | first :: rest =>
    let arcs := min (first / 40) 2 :: (first - 40 * min (first / 40) 2) :: rest
    if oidArcsOk arcs ∧ encodeOid arcs = bs then some arcs else none
  | [] => none

/-! ### Building and reading TLVs -/

/-- A primitive encoding of the universal class. -/
public def Tlv.primitive (tagNumber : Nat) (contents : List UInt8) : Tlv :=
  ⟨.universal, false, tagNumber, contents⟩

/-- A constructed encoding whose contents octets are the encodings of `components`. -/
public def Tlv.ofComponents (tagClass : TagClass) (tagNumber : Nat) (components : List Tlv) : Tlv :=
  ⟨tagClass, true, tagNumber, (components.map Tlv.encode).flatten⟩

/-- A SEQUENCE or SEQUENCE OF. -/
public def Tlv.sequence (components : List Tlv) : Tlv := Tlv.ofComponents .universal tagSequence components

/-- A SET OF, its components in the order given. -/
public def Tlv.setOf (components : List Tlv) : Tlv := Tlv.ofComponents .universal tagSet components

/-- `[n] EXPLICIT`. -/
public def Tlv.explicit (n : Nat) (t : Tlv) : Tlv := Tlv.ofComponents .context n [t]

public def primitive? (tagNumber : Nat) (t : Tlv) : Option (List UInt8) :=
  if t.tagClass = .universal ∧ t.tagNumber = tagNumber ∧ t.constructed = false then
    some t.contents
  else none

public def sequence? (t : Tlv) : Option (List Tlv) :=
  if t.tagClass = .universal ∧ t.tagNumber = tagSequence then t.components else none

/-- The value inside `[n] EXPLICIT`. -/
public def explicit? (n : Nat) (t : Tlv) : Option Tlv :=
  if t.tagClass = .context ∧ t.tagNumber = n then
    match t.components with
    | some [x] => some x
    | _ => none
  else none

/-- The tag `[n]` of the context-specific class. -/
public def isTagged (n : Nat) (t : Tlv) : Bool := t.tagClass == .context && t.tagNumber == n

/-- The universal tag `n`. -/
public def isUniversal (n : Nat) (t : Tlv) : Bool := t.tagClass == .universal && t.tagNumber == n

/-- An `OPTIONAL` component: the first component if `p` holds for it, and the components after
it. -/
public def optionalComponent {α : Type} (p : α → Bool) : List α → Option α × List α
  | t :: ts => if p t then (some t, ts) else (none, t :: ts)
  | [] => (none, [])

public def oidTlv (arcs : List Nat) : Tlv := Tlv.primitive tagOid (encodeOid arcs)

public def oid? (t : Tlv) : Option (List Nat) := (primitive? tagOid t).bind decodeOid

public def intTlv (i : Int) : Tlv := Tlv.primitive tagInt (intOctets i)

/-- The value of an INTEGER in the fewest octets. -/
public def int? (t : Tlv) : Option Int :=
  (primitive? tagInt t).bind fun c =>
    if intOctets (intOfOctets c) = c then some (intOfOctets c) else none

/-- The value of a non-negative INTEGER. -/
public def nonNegativeIntegerValue? (t : Tlv) : Option Nat :=
  match primitive? tagInt t with
  -- OpenSSL deviates from X.690 §8.3.2: it accepts leading zero octets.
  | some (x :: rest) => if x < 0x80 then some (beValue (x :: rest)) else none
  | _ => none

/-- A BIT STRING: `bytes`, of which the last `unusedBits` bits are not part of the value. -/
public structure BitString where
  unusedBits : Fin (maxUnusedBits + 1)
  bytes : List UInt8
  deriving Repr, @[expose] DecidableEq, Inhabited

public def BitString.contents (b : BitString) : List UInt8 := UInt8.ofNat b.unusedBits :: b.bytes

public def BitString.ofContents? : List UInt8 → Option BitString
  | [] => none
  | count :: bytes =>
    if h : count.toNat < maxUnusedBits + 1 then some ⟨⟨count.toNat, h⟩, bytes⟩ else none

public def BitString.valid (b : BitString) : Bool := bitStringOk b.unusedBits b.bytes

public def BitString.toTlv (b : BitString) : Tlv := Tlv.primitive tagBitString b.contents

/-- A BIT STRING under `[n] IMPLICIT`. -/
public def BitString.implicit (n : Nat) (b : BitString) : Tlv := ⟨.context, false, n, b.contents⟩

public def bitString? (t : Tlv) : Option BitString :=
  (primitive? tagBitString t).bind BitString.ofContents?

/-! ### SET OF order -/

/-- The order of §11.6: the shorter string padded at its trailing end with zero octets, then the
first octet that differs decides. -/
def paddedLe (a b : List UInt8) : Bool :=
  decide (a ++ List.replicate (b.length - a.length) 0 ≤ b ++ List.replicate (a.length - b.length) 0)

def insertLex (x : List UInt8) : List (List UInt8) → List (List UInt8)
  | [] => [x]
  | y :: ys => if paddedLe x y then x :: y :: ys else y :: insertLex x ys

/-- Insertion sort in the order of §11.6. -/
public def sortLex : List (List UInt8) → List (List UInt8)
  | [] => []
  | x :: xs => insertLex x (sortLex xs)

public def sortedLex : List (List UInt8) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => paddedLe a b && sortedLex (b :: rest)

end Spec.Asn1
