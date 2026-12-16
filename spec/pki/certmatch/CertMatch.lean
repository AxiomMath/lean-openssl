module

-- `decide` in the examples unfolds `String.toUTF8` and `List.splitOn`, which core does not
-- expose to a module.
import all Init.Data.String.Defs
import all Init.Data.List.SplitOn.Basic
public import Byte

/-!
# Service identity in TLS

Sources: [RFC 9525](https://www.rfc-editor.org/rfc/rfc9525)
- `IdentifierType`, `PresentedIdentifier`, `ReferenceIdentifier`:
  [§1.5](https://www.rfc-editor.org/rfc/rfc9525#section-1.5) (DNS-ID, IP-ID) and
  [§6.1.1](https://www.rfc-editor.org/rfc/rfc9525#section-6.1.1)
- `labels`, `maxLabelLength`: [RFC 1034 §3.1](https://www.rfc-editor.org/rfc/rfc1034#section-3.1),
  which §6.3 refers to
- `isReferenceName`, `ReferenceIdentifier.isValid`:
  [§2](https://www.rfc-editor.org/rfc/rfc9525#section-2) and §6.1.1
- `meetsWildcardRequirements`, `wildcardLabelMatches`, `domainNameMatches`:
  [§6.3](https://www.rfc-editor.org/rfc/rfc9525#section-6.3)
- `identifierMatches`: [§6.2](https://www.rfc-editor.org/rfc/rfc9525#section-6.2) and
  [§6.4](https://www.rfc-editor.org/rfc/rfc9525#section-6.4)
- `checkServiceIdentity`: [§6.6](https://www.rfc-editor.org/rfc/rfc9525#section-6.6)

The reference identifiers are DNS-IDs and IP-IDs only: SRV-IDs and URI-IDs also need the
application service type (§6.5).
-/

namespace Spec.CertMatch

open Spec.Byte (asciiCaseFoldLower isAsciiAlphaNum dot)

/-- The type of a `subjectAltName` entry: `dNSName`, `iPAddress`, or any other type. -/
public inductive IdentifierType where
  | dnsId
  | ipId
  | other
  deriving Repr, @[expose] DecidableEq, Inhabited

/-- A `subjectAltName` entry: the octets of a `dNSName` or an `iPAddress`. -/
public structure PresentedIdentifier where
  type : IdentifierType
  value : List UInt8
  deriving Repr, @[expose] DecidableEq, Inhabited

/-- A DNS domain name, or the octets of an IP address. -/
public inductive ReferenceIdentifier where
  | dnsId (name : List UInt8)
  | ipId (address : List UInt8)
  deriving Repr, @[expose] DecidableEq, Inhabited

def hyphen : UInt8 := '-'.toUInt8
def underscore : UInt8 := '_'.toUInt8
/-- The wildcard character. -/
def star : UInt8 := '*'.toUInt8

/-- The labels of a domain name in text form, left to right. -/
def labels (name : List UInt8) : List (List UInt8) := name.splitOn dot

def maxLabelLength : Nat := 63

/-- A domain name of 2 to 256 octets, with an optional leading `.` (see `domainNameMatches`). -/
def isReferenceName (name : List UInt8) : Bool :=
  2 ≤ name.length && name.length ≤ 256 &&
    (labels (if name.head? == some dot then name.tail else name)).all fun label =>
      !label.isEmpty && label.length ≤ maxLabelLength
        && label.all (fun b => isAsciiAlphaNum b || b == hyphen || b == underscore)
        && label.head? != some hyphen && label.getLast? != some hyphen

/-- An IPv4 address has 4 octets, an IPv6 address 16. -/
def ReferenceIdentifier.isValid : ReferenceIdentifier → Bool
  -- Unspecified in RFC 9525 §6.3, which uses DNS labels; OpenSSL's choice: its DNS input syntax
  -- accepts underscores and a leading period.
  | .dnsId name => isReferenceName name
  | .ipId address => address.length == 4 || address.length == 16

/-- There is only one wildcard character, and it is in the left-most label. -/
def meetsWildcardRequirements (presented : List UInt8) : Bool :=
  presented.count star == 1 &&
    match labels presented with
    | first :: rest =>
      -- OpenSSL deviates from RFC 9525 §6.3: it also requires two labels after the wildcard.
      2 ≤ rest.length &&
        -- OpenSSL deviates from RFC 9525 §6.3: the wildcard character can also be the first or
        -- the last character of a longer label, but not after `-`.
        (first.head? == some star ||
          first.getLast? == some star && first.dropLast.getLast? != some hyphen)
    | [] => false

/-- The left-most label of a presented identifier, with its `*`, matches `label`. -/
def wildcardLabelMatches (first label : List UInt8) : Bool :=
  let before := first.takeWhile (· != star)
  let after := first.drop (before.length + 1)
  before.length + after.length ≤ label.length && before.isPrefixOf label &&
    after.isSuffixOf label &&
    -- OpenSSL excludes A-labels from its partial wildcard matching.
    (first == [star] || !"xn--".toUTF8.toList.isPrefixOf label)

/-- Each label must match, as case-insensitive ASCII, and a wildcard label matches exactly one
label. -/
def domainNameMatches (presented reference : List UInt8) : Bool :=
  let p := presented.map asciiCaseFoldLower
  let r := reference.map asciiCaseFoldLower
  if r.head? == some dot then
    -- OpenSSL deviates from RFC 9525 §6.3: a reference identifier with a leading `.` matches
    -- each presented identifier that ends with it and has no zero octet.
    r.isSuffixOf p && !p.contains 0
  else if p.contains star then
    match labels p, labels r with
    | first :: rest, label :: referenceRest =>
      meetsWildcardRequirements p && wildcardLabelMatches first label && rest == referenceRest &&
        -- A reference identifier with `_` matches no wildcard.
        -- Unspecified in RFC 9525 §6.1.1; OpenSSL's choice.
        !r.contains underscore
    | _, _ => false
  else p == r

def identifierMatches (presented : PresentedIdentifier) : ReferenceIdentifier → Bool
  | .dnsId name => presented.type == .dnsId && domainNameMatches presented.value name
  | .ipId address => presented.type == .ipId && presented.value == address

/-- The subject's Common Name is not an input (§2). -/
public def checkServiceIdentity (presented : List PresentedIdentifier) (reference : ReferenceIdentifier) :
    Bool :=
  reference.isValid && presented.any (identifierMatches · reference)

end Spec.CertMatch
