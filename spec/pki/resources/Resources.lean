module

public import Asn1
public import Ber
public import X509
import all Endian

/-!
# X.509 extensions for IP addresses and AS identifiers

Sources: [RFC 3779](https://www.rfc-editor.org/rfc/rfc3779):
- `idPeIpAddrBlocks`, `Choice`, `AddressOrRange`, `AddressFamily`, `ipAddrBlocks?`: the syntax of
  [§2.2.3](https://www.rfc-editor.org/rfc/rfc3779#section-2.2.3)
- `addressLength`, `familyLengthOk`, `expand`, `bounds`, `isPrefixBlock`, `addressesCanonical`,
  `familiesCanonical`: the canonical form of [§2.2.3.3](https://www.rfc-editor.org/rfc/rfc3779#section-2.2.3.3) to [§2.2.3.9](https://www.rfc-editor.org/rfc/rfc3779#section-2.2.3.9)
- `addressesContain`, `addressStep`, `addressesValid`:
  [§2.3](https://www.rfc-editor.org/rfc/rfc3779#section-2.3)
- `idPeAutonomousSysIds`, `AsIdOrRange`, `AsIdentifiers`, `asIdentifiers?`: the syntax of
  [§3.2.3](https://www.rfc-editor.org/rfc/rfc3779#section-3.2.3)
- `asIdsCanonical`: the canonical form of [§3.2.3.4](https://www.rfc-editor.org/rfc/rfc3779#section-3.2.3.4) to [§3.2.3.8](https://www.rfc-editor.org/rfc/rfc3779#section-3.2.3.8)
- `asIdsContain`, `asStep`, `asIdsValid`: [§3.3](https://www.rfc-editor.org/rfc/rfc3779#section-3.3)
- `idPeIpAddrBlocksV2`, `idPeAutonomousSysIdsV2`: the identifiers of the alternative extensions,
  [RFC 8360 §4.2.2.1](https://www.rfc-editor.org/rfc/rfc8360#section-4.2.2.1) and
  [§4.2.2.3](https://www.rfc-editor.org/rfc/rfc8360#section-4.2.2.3)

The callers give the extensions of a path, the end-entity certificate first, the trust anchor
last. The alternative RPKI validation rules in [RFC 8360 §4.2.2](https://www.rfc-editor.org/rfc/rfc8360#section-4.2.2)
use different extension identifiers, `idPeIpAddrBlocksV2` and `idPeAutonomousSysIdsV2`; this module
names them and does not read those extensions.
-/

namespace Spec.Resources

open Spec.Asn1 (Tlv BitString tagNull tagOctetString primitive? sequence? sequenceOf? explicit?
  isTagged optionalComponent int? bitString?)

public def idPeIpAddrBlocks : List Nat := [1, 3, 6, 1, 5, 5, 7, 1, 7]
public def idPeAutonomousSysIds : List Nat := [1, 3, 6, 1, 5, 5, 7, 1, 8]
public def idPeIpAddrBlocksV2 : List Nat := [1, 3, 6, 1, 5, 5, 7, 1, 28]
public def idPeAutonomousSysIdsV2 : List Nat := [1, 3, 6, 1, 5, 5, 7, 1, 29]

/-- `inherit`, or a list. -/
public inductive Choice (α : Type) where
  | inherit
  | items (list : List α)

public inductive AddressOrRange where
  | addressPrefix (address : BitString)
  | addressRange (min max : BitString)

public structure AddressFamily where
  addressFamily : List UInt8
  choice : Choice AddressOrRange

public inductive AsIdOrRange where
  | id (n : Int)
  | range (min max : Int)

public structure AsIdentifiers where
  asnum : Option (Choice AsIdOrRange)
  rdi : Option (Choice AsIdOrRange)

/-! ## Decoding -/

def choice? {α : Type} (item? : Tlv → Option α) (t : Tlv) : Option (Choice α) :=
  if primitive? tagNull t = some [] then some .inherit
  -- OpenSSL deviates from RFC 3779 §2.2.3 and §3.2.3 (X.690 §8.10.1): it reads a SEQUENCE OF of
  -- the primitive form by its contents octets (4.1.0 crypto/asn1/tasn_dec.c,
  -- `asn1_template_noexp_d2i`).
  else (sequenceOf? t).bind fun ts => (ts.mapM item?).map .items

def addressOrRange? (t : Tlv) : Option AddressOrRange :=
  match bitString? t, sequence? t with
  | some b, _ => some (.addressPrefix b)
  | none, some [min, max] => do some (.addressRange (← bitString? min) (← bitString? max))
  | _, _ => none

/-- The families of an `IPAddrBlocks`. -/
-- OpenSSL deviates from RFC 3779 §2.2.3.3: it decodes an `addressFamily` of any length.
-- OpenSSL deviates from RFC 3779 §2.2.3 (X.690 §8.10.1): it reads the SEQUENCE OF of the primitive
-- form by its contents octets (4.1.0 crypto/asn1/tasn_dec.c, `asn1_template_noexp_d2i`).
public def ipAddrBlocks? (extnValue : List UInt8) : Option (List AddressFamily) :=
  ((Spec.X509.extensionTlv? extnValue).bind sequenceOf?).bind (·.mapM fun f =>
    match sequence? f with
    | some [family, choice] => do
      some ⟨← primitive? tagOctetString family, ← choice? addressOrRange? choice⟩
    | _ => none)

def asIdOrRange? (t : Tlv) : Option AsIdOrRange :=
  match int? t, sequence? t with
  | some n, _ => some (.id n)
  | none, some [min, max] => do some (.range (← int? min) (← int? max))
  | _, _ => none

public def asIdentifiers? (extnValue : List UInt8) : Option AsIdentifiers :=
  match (Spec.X509.extensionTlv? extnValue).bind sequence? with
  | some cs =>
    let (asnum, cs) := optionalComponent (isTagged 0) cs
    let (rdi, cs) := optionalComponent (isTagged 1) cs
    let choice (n : Nat) (t : Tlv) := (explicit? n t).bind (choice? asIdOrRange?)
    if cs = [] then do some ⟨← asnum.mapM (choice 0), ← rdi.mapM (choice 1)⟩ else none
  | none => none

/-! ## IP addresses -/

/-- The octets of an address of the family: 4 for IPv4, 16 for IPv6, and 0 for any other, whose
addresses OpenSSL compares as addresses of no octets. -/
def addressLength (f : AddressFamily) : Nat :=
  match f.addressFamily with
  | 0 :: 1 :: _ => 4
  | 0 :: 2 :: _ => 16
  | _ => 0

/-- An AFI and an optional SAFI (§2.2.3.3). -/
def familyLengthOk (f : AddressFamily) : Bool :=
  2 ≤ f.addressFamily.length && f.addressFamily.length ≤ 3

/-- The address of `length` octets that starts with the bits of `b` and goes on with `fill`
(§2.2.3.8); `unused` masks the unused bits of the last octet, which a BIT STRING without unused
bits does not have. -/
def expand (b : BitString) (length : Nat) (fill : UInt8) : Option Nat :=
  if b.bytes.length > length then none
  else
    let unused := 0xFF >>> (8 - b.unusedBits.val.toUInt8)
    let last (x : UInt8) := if b.unusedBits.val = 0 then x
      else if fill = 0 then x &&& ~~~unused else x ||| unused
    let bytes := b.bytes.dropLast ++ (b.bytes.getLast?.map last).toList
    some (Spec.Endian.beValue (bytes ++ List.replicate (length - b.bytes.length) fill))

/-- The lowest and the highest address. -/
def bounds (length : Nat) : AddressOrRange → Option (Nat × Nat)
  | .addressPrefix b => do some (← expand b length 0, ← expand b length 0xFF)
  | .addressRange min max => do some (← expand min length 0, ← expand max length 0xFF)

/-- The range is the block of one prefix (§2.2.3.7). -/
def isPrefixBlock (length min max : Nat) : Bool :=
  (List.range (8 * length + 1)).any fun n => min % 2 ^ n = 0 && max = min + 2 ^ n - 1

/-- §2.2.3.6: in ascending order, neither overlapping nor adjacent, and a range only where no
prefix can stand for it. -/
-- OpenSSL deviates from RFC 3779 §2.2.3.9: it checks the canonical form on the expanded addresses
-- only, so it accepts a minimum with trailing zero bits, a maximum with trailing one bits, and a
-- maximum with no 1 bit.
def addressesCanonical (length : Nat) (l : List AddressOrRange) : Bool :=
  let isRange : AddressOrRange → Bool
    | .addressRange .. => true
    | .addressPrefix _ => false
  !l.isEmpty &&
    (l.zip l.tail).all (fun (a, b) =>
      match bounds length a, bounds length b with
      | some (aMin, aMax), some (bMin, bMax) =>
        aMin < bMin && aMin ≤ aMax && bMin ≤ bMax && aMax + 1 < bMin &&
          !(isRange a && isPrefixBlock length aMin aMax)
      | _, _ => false) &&
    match l.getLast? with
    | some (.addressRange min max) =>
      (bounds length (.addressRange min max)).any fun (lo, hi) =>
        lo ≤ hi && !isPrefixBlock length lo hi
    | _ => true

/-- §2.2.3.3 and §2.2.3.5: the families in ascending order of `addressFamily`, each with
`inherit` or a canonical list. -/
def familiesCanonical (fs : List AddressFamily) : Bool :=
  (fs.zip fs.tail).all (fun (a, b) =>
    familyLengthOk a && familyLengthOk b && decide (a.addressFamily < b.addressFamily)) &&
    fs.all fun f =>
      match f.choice with
      | .inherit => true
      | .items l => familyLengthOk f && addressesCanonical (addressLength f) l

/-- Each address of `child` is in one entry of `parent`, both in ascending order. -/
def addressesContain (length : Nat) (parent : List AddressOrRange) :
    List AddressOrRange → Bool
  | [] => true
  | c :: cs =>
    match bounds length c with
    | none => false
    | some (cMin, cMax) =>
      match parent.dropWhile fun p => (bounds length p).any (·.2 < cMax) with
      | p :: rest => (bounds length p).any (·.1 ≤ cMin) && addressesContain length (p :: rest) cs
      | [] => false

/-- The answer of §2.3 for a path: valid, invalid, or invalid where OpenSSL gives no reason. -/
public inductive Outcome where
  | valid
  | invalid
  /-- Unspecified in RFC 3779 §2.3; OpenSSL's choice: an `addressFamily` of the wrong length where
  it compares the families of two certificates, or looks at the trust anchor's, fails without a
  reason (4.1.0 crypto/x509/v3_addr.c, `addr_validate_path_internal`'s `goto done` after
  `IPAddressFamily_check_len`). -/
  | unexplained
  deriving Repr, @[expose] DecidableEq

/-- One step up the path: the families of the certificate below with each list replaced by the
issuer's, or why the issuer does not have them. -/
def addressStep (child : List AddressFamily) : Option (List AddressFamily) →
    Except Outcome (List AddressFamily)
  | none =>
    match child.find? fun f => !(familyLengthOk f && f.choice matches .inherit) with
    | none => .ok child
    | some f => .error (if familyLengthOk f then .invalid else .unexplained)
  | some parent =>
    if !familiesCanonical parent then .error .invalid
    else child.mapM fun c =>
      match parent.find? (·.addressFamily == c.addressFamily), c.choice with
      | none, .items _ => .error .invalid
      | none, .inherit => .ok c
      | some p, cChoice =>
        if !(familyLengthOk c && familyLengthOk p) then .error .unexplained
        else match p.choice, cChoice with
          | .items _, .inherit => .ok p
          | .items pl, .items cl =>
            if addressesContain (addressLength c) pl cl then .ok p else .error .invalid
          | .inherit, _ => .ok c

/-- §2.3 for a path whose end-entity certificate has `IPAddrBlocks`. -/
-- OpenSSL deviates from RFC 3779 §2.3: it checks the certificates above the end-entity
-- certificate only if that has the extension, and only for its address families.
public def addressesValid : List (Option (List AddressFamily)) → Outcome
  | [] | none :: _ => .valid
  | some endEntity :: above =>
    if !familiesCanonical endEntity then .invalid
    else match above.foldlM addressStep endEntity with
      | .error o => o
      | .ok child =>
        -- The trust anchor does not inherit.
        match ((some endEntity :: above).getLast?).join with
        | none => .valid
        | some anchor =>
          match anchor.find? fun p => !familyLengthOk p ||
              (p.choice matches .inherit && child.any (·.addressFamily == p.addressFamily)) with
          | none => .valid
          | some p => if familyLengthOk p then .invalid else .unexplained

/-! ## AS identifiers -/

def asBounds : AsIdOrRange → Int × Int
  | .id n => (n, n)
  | .range min max => (min, max)

/-- §3.2.3.4 to §3.2.3.8 for one choice: in ascending order, neither overlapping nor adjacent. -/
def asIdsCanonical : Option (Choice AsIdOrRange) → Bool
  | none | some .inherit => true
  | some (.items l) =>
    !l.isEmpty &&
      (l.zip l.tail).all (fun (a, b) =>
        let (aMin, aMax) := asBounds a
        let (bMin, bMax) := asBounds b
        aMin < bMin && aMin ≤ aMax && bMin ≤ bMax && aMax + 1 < bMin) &&
      l.getLast?.all fun a => (asBounds a).1 ≤ (asBounds a).2

def asIdsContain (parent : List AsIdOrRange) : List AsIdOrRange → Bool
  | [] => true
  | c :: cs =>
    match parent.dropWhile fun p => (asBounds p).2 < (asBounds c).2 with
    | p :: rest => (asBounds p).1 ≤ (asBounds c).1 && asIdsContain (p :: rest) cs
    | [] => false

/-- What one choice of the certificate below stands for: `inherit`, or the identifiers. -/
structure AsState where
  inherit : Bool
  ids : Option (List AsIdOrRange)

/-- One step up for one choice of an issuer that has `ASIdentifiers`. -/
def asStep (st : AsState) : Option (Choice AsIdOrRange) → Option AsState
  | none => if st.ids.isSome then none else some st
  | some .inherit => some st
  | some (.items l) =>
    if st.inherit || st.ids.all (asIdsContain l) then some ⟨false, some l⟩ else none

def asStart : Option (Choice AsIdOrRange) → AsState
  | some .inherit => ⟨true, none⟩
  | some (.items l) => ⟨false, some l⟩
  | none => ⟨false, none⟩

/-- §3.3 for a path whose end-entity certificate has `ASIdentifiers`. -/
-- OpenSSL deviates from RFC 3779 §3.3: it checks the certificates above the end-entity
-- certificate only if that has the extension.
public def asIdsValid : List (Option AsIdentifiers) → Bool
  | [] | none :: _ => true
  | some endEntity :: above =>
    asIdsCanonical endEntity.asnum && asIdsCanonical endEntity.rdi &&
      (above.foldl (fun st e => st.bind fun (asnum, rdi) =>
        match e with
        | none => if asnum.ids.isSome || rdi.ids.isSome then none else some (asnum, rdi)
        | some x =>
          if !(asIdsCanonical x.asnum && asIdsCanonical x.rdi) then none
          else do some (← asStep asnum x.asnum, ← asStep rdi x.rdi))
        (some (asStart endEntity.asnum, asStart endEntity.rdi))).isSome &&
      -- The trust anchor does not inherit.
      (((some endEntity :: above).getLast?).join).all fun anchor =>
        !(anchor.asnum matches some .inherit) && !(anchor.rdi matches some .inherit)

end Spec.Resources
