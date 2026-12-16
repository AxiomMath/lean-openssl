module

-- `decide` in the examples unfolds `String.toUTF8`, which core does not expose to a module.
import all Init.Data.String.Defs
public import Byte
import Punycode

/-!
# X.509 name constraints

Sources: [RFC 5280](https://www.rfc-editor.org/rfc/rfc5280), with the updates of
[RFC 9549](https://www.rfc-editor.org/rfc/rfc9549):
- `Form`, `GeneralName`: [§4.2.1.6](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.6)
- `Subtree`, `hostMatchesConstraint`, `ipAddressMatchesConstraint`, `selects`,
  `Rejection`, `cannotUse`, `permittedMatch`, `nameRejection`, `nameConstraintsCheck`:
  [§4.2.1.10](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.10); the host of a URI is
  compared in lowercase ([§7.4](https://www.rfc-editor.org/rfc/rfc5280#section-7.4), step 2)
- `dnsNameMatchesConstraint`: §4.2.1.10, and
  [RFC 9549 §2.3](https://www.rfc-editor.org/rfc/rfc9549#section-2.3) (RFC 5280 §7.2)
- `mailHost`, `mailLocalPart`: the `Mailbox` syntax of
  [RFC 5321 §4.1.2](https://www.rfc-editor.org/rfc/rfc5321#section-4.1.2)
- `emailMatchesConstraint`: [RFC 9549 §2.2](https://www.rfc-editor.org/rfc/rfc9549#section-2.2)
  (RFC 5280 §4.2.1.10), and [RFC 9549 §2.5](https://www.rfc-editor.org/rfc/rfc9549#section-2.5)
  (RFC 5280 §7.5.1, the host part)
- `directoryNameMatchesConstraint`: §4.2.1.10, on encodings that the caller makes with the
  rules of [§7.1](https://www.rfc-editor.org/rfc/rfc5280#section-7.1)
- `comparable`: [§4.2.1.6](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.6) and
  [§4.2.1.10](https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.10)
- `effectiveForm`, `utf8Encode`, `uLabels`, `constraintULabels`,
  `smtpUtf8MailboxMatch?`:
  [RFC 9598 §6](https://www.rfc-editor.org/rfc/rfc9598#section-6),
  with the A-labels of [RFC 5890 §2.3.2.1](https://www.rfc-editor.org/rfc/rfc5890#section-2.3.2.1)
  decoded by [RFC 3492 §6.2](https://www.rfc-editor.org/rfc/rfc3492#section-6.2)
  (spec/encoding/punycode) and the UTF-8 of
  [RFC 3629 §3](https://www.rfc-editor.org/rfc/rfc3629#section-3)

The caller collects the names of a certificate and reduces a URI to its host.
-/

namespace Spec.NameConstr

open Spec.Byte (asciiCaseFoldLower dot)

/-- The `GeneralName` alternatives that name constraints apply to. -/
public inductive Form where
  /-- `rfc822Name`. -/
  | email
  /-- `dNSName`. -/
  | dns
  /-- `directoryName`. -/
  | directoryName
  /-- `uniformResourceIdentifier`. -/
  | uri
  /-- `iPAddress`. -/
  | ip
  /-- `otherName`: one form for each `type-id`. -/
  | other
  /-- An `otherName` `SmtpUTF8Mailbox` (RFC 9598 §3). -/
  | smtpUtf8Mailbox
  | x400Address
  | ediPartyName
  /-- `registeredID`. -/
  | registeredId
  deriving Repr, @[expose] DecidableEq, Inhabited

/-- The `value` of a `uri` is its host, of an `smtpUtf8Mailbox` the octets of its UTF8String, and
`badSyntax` means that the caller could not read the name as its form requires. -/
public structure GeneralName where
  form : Form
  value : List UInt8
  badSyntax : Bool := false
  deriving Repr, @[expose] DecidableEq, Inhabited

/-- A `GeneralSubtree`, where `minimumOrMaximum` means a `minimum` other than zero, or a
`maximum`. -/
public structure Subtree where
  form : Form
  excluded : Bool
  value : List UInt8
  minimumOrMaximum : Bool
  deriving Repr, @[expose] DecidableEq, Inhabited

def atSign : UInt8 := '@'.toUInt8

/-- A constraint that begins with a period is a domain, and any other constraint is one host. -/
def hostMatchesConstraint (constraint host : List UInt8) : Bool :=
  let c := constraint.map asciiCaseFoldLower
  let h := host.map asciiCaseFoldLower
  if c.head? == some dot then c.isSuffixOf h && h != c else h == c

/-- The names made by adding zero or more labels to the left of the constraint. -/
-- Unspecified in RFC 5280 §4.2.1.6 (wildcards); OpenSSL's choice: `*` is an ordinary character, so
-- the constraint `x.example.com` does not select `*.example.com`, which host matching accepts for
-- `x.example.com`.
def dnsNameMatchesConstraint (constraint name : List UInt8) : Bool :=
  let c := constraint.map asciiCaseFoldLower
  let n := name.map asciiCaseFoldLower
  c.isEmpty || n == c || (dot :: c).isSuffixOf n ||
    -- OpenSSL deviates from RFC 5280 §4.2.1.10: a constraint that begins with a period is
    -- satisfied by the names that end with it.
    c.head? == some dot && c.isSuffixOf n

/-- The host part of a mail address: the bytes after its last `@`, as a quoted local part can
have one. -/
def mailHost (address : List UInt8) : List UInt8 :=
  (address.reverse.takeWhile (· != atSign)).reverse

/-- The local part of a mail address: the bytes before its last `@`. -/
def mailLocalPart (address : List UInt8) : List UInt8 :=
  address.take (address.length - (mailHost address).length - 1)

/-- A constraint is a host, or a domain if it begins with a period, and applies to the host part
of the address. -/
def emailMatchesConstraint (constraint address : List UInt8) : Bool :=
  let c := constraint.map asciiCaseFoldLower
  let host := (mailHost address).map asciiCaseFoldLower
  if constraint.contains atSign then
    -- OpenSSL deviates from RFC 9549 §2.2: a constraint with `@` is one mailbox, or with nothing
    -- before the `@` one host; it compares the local parts as they are.
    ((mailLocalPart constraint).isEmpty || mailLocalPart constraint == mailLocalPart address) &&
      mailHost c == host
  else if c.head? == some dot then
    -- Unspecified in RFC 9549 §2.2, which matches subdomains here; OpenSSL's choice: it also
    -- matches a malformed host whose first octet is the leading period of the constraint itself.
    c.isSuffixOf host
  else host == c

/-- The constraint is an address and a mask of the same length; the name matches when it is
equal to the address on the bits of the mask. -/
-- OpenSSL deviates from RFC 5280 §4.2.1.10: it does not check that the mask is a CIDR prefix or
-- that the address has no bits outside it.
def ipAddressMatchesConstraint (constraint name : List UInt8) : Bool :=
  let address := constraint.take name.length
  let mask := constraint.drop name.length
  constraint.length == 2 * name.length &&
    name.zipWith (· &&& ·) mask == address.zipWith (· &&& ·) mask

/-- The values are the encodings of the RDNs one after the other, so a prefix of RDNs is a prefix
of bytes. -/
def directoryNameMatchesConstraint (constraint name : List UInt8) : Bool :=
  constraint.isPrefixOf name

/-- The form of the subtrees that apply to a name of form `f`. -/
def effectiveForm : Form → Form
  | .smtpUtf8Mailbox => .email
  | f => f

/-- Whether the subtree applies to the name: the same form, and for an `otherName` the same
`type-id`. -/
public def selects (s : Subtree) (n : GeneralName) : Bool :=
  s.form == effectiveForm n.form && (n.form != .other || s.value == n.value)

/-- The UTF-8 encoding of a code point. -/
def utf8Encode (c : Nat) : Option (List UInt8) :=
  let cont (shift : Nat) : UInt8 := UInt8.ofNat (0x80 + c / 2 ^ shift % 0x40)
  if c < 0x80 then some [UInt8.ofNat c]
  else if c < 0x800 then some [UInt8.ofNat (0xC0 + c / 2 ^ 6), cont 0]
  -- OpenSSL deviates from RFC 3629 §3: it also encodes the surrogates U+D800 to U+DFFF.
  else if c < 0x10000 then some [UInt8.ofNat (0xE0 + c / 2 ^ 12), cont 6, cont 0]
  else if c < 0x110000 then some [UInt8.ofNat (0xF0 + c / 2 ^ 18), cont 12, cont 6, cont 0]
  else none

/-- The labels of a domain, each that begins with `xn--` as the UTF-8 of its decoded A-label. -/
def uLabels (domain : List UInt8) : Option (List UInt8) :=
  let aLabelPrefix := "xn--".toUTF8.toList
  ((domain.splitOn dot).mapM fun label =>
    if aLabelPrefix.isPrefixOf label then
      (Spec.Punycode.decode (label.drop aLabelPrefix.length)).bind fun cs =>
        (cs.mapM utf8Encode).map List.flatten
    else some label).map ([dot].intercalate ·)

/-- The domain of an rfc822Name constraint as OpenSSL compares it with an `SmtpUTF8Mailbox`. -/
def constraintULabels (constraint : List UInt8) : Option (List UInt8) :=
  -- OpenSSL deviates from RFC 9598 §6: it decodes the constraint's A-labels to Unicode and
  -- doubles a leading period. The RFC compares lowercase ASCII labels and keeps one period.
  if constraint.head? == some dot then
    -- Unspecified in RFC 9598 §6; OpenSSL's choice: the decoded domain has at most 255 octets,
    -- 254 after the period.
    (uLabels constraint).bind fun u => if u.length ≤ 254 then some (dot :: u) else none
  else (uLabels constraint).bind fun u => if u.length ≤ 255 then some u else none

/-- A constraint that begins with a period is a suffix of the address, and any other constraint
is its host part. -/
def smtpUtf8MailboxMatch? (constraint address : List UInt8) : Option Bool :=
  (constraintULabels constraint).map fun u =>
    let c := u.map asciiCaseFoldLower
    -- OpenSSL chooses the suffix case from the original constraint.
    if constraint.head? == some dot then
      -- OpenSSL deviates from RFC 9598 §6: the suffix is one of the whole address.
      c.length < address.length && c.isSuffixOf (address.map asciiCaseFoldLower)
    else (mailHost address).map asciiCaseFoldLower == c

def emailComparable (constraint address : List UInt8) : Bool :=
  let localPart := mailLocalPart constraint
  address.contains atSign &&
    -- Unspecified in RFC 9549 §2.2, which defines only host and domain constraints; OpenSSL's
    -- choice for the obsolete mailbox constraint: reject a raw NUL in equal-length local parts.
    !(constraint.contains atSign && !localPart.isEmpty &&
      localPart.length == (mailLocalPart address).length &&
      (localPart.contains 0 || (mailLocalPart address).contains 0))

/-- The syntax test and the raw match for one name form. An undecodable domain has no match result. -/
structure Comparison where
  syntaxOk : Bool
  matched : Option Bool

def compareForm (form : Form) (constraint name : List UInt8) : Comparison :=
  match form with
  | .email => ⟨emailComparable constraint name, some (emailMatchesConstraint constraint name)⟩
  | .dns => ⟨true, some (dnsNameMatchesConstraint constraint name)⟩
  | .directoryName => ⟨true, some (directoryNameMatchesConstraint constraint name)⟩
  | .uri => ⟨true, some (hostMatchesConstraint constraint name)⟩
  | .ip =>
    ⟨(name.length == 4 || name.length == 16) && (constraint.length == 8 || constraint.length == 32),
      some (ipAddressMatchesConstraint constraint name)⟩
  | .smtpUtf8Mailbox =>
    ⟨!constraint.contains 0 && name.contains atSign, smtpUtf8MailboxMatch? constraint name⟩
  | .other | .x400Address | .ediPartyName | .registeredId => ⟨false, some false⟩

/-- Whether an applicable subtree and name have compatible syntax. -/
public def comparable (s : Subtree) (n : GeneralName) : Bool :=
  !n.badSyntax && (compareForm n.form s.value n.value).syntaxOk

/-- The raw match for the name’s form. -/
public def subtreeMatches (s : Subtree) (n : GeneralName) : Bool :=
  (compareForm n.form s.value n.value).matched.getD false

/-- Why OpenSSL rejects a name. -/
public inductive Rejection where
  /-- §4.2.1.10: the name is outside the permitted subtrees or in an excluded one, or a subtree
  that applies cannot be used. -/
  | constraint
  /-- The domain of an rfc822Name constraint that OpenSSL cannot decode for an
  `SmtpUTF8Mailbox`. -/
  | undecodable
  deriving Repr, @[expose] DecidableEq

/-- Compare a selected subtree, retaining OpenSSL's distinct failure for an undecodable domain. -/
def compareSubtree (s : Subtree) (n : GeneralName) : Except Rejection Bool := do
  if s.minimumOrMaximum || n.badSyntax then throw .constraint
  let result := compareForm n.form s.value n.value
  unless result.syntaxOk do throw .constraint
  -- Unspecified in RFC 9598 §6; OpenSSL's choice.
  result.matched.elim (.error .undecodable) .ok

/-- Why an applicable subtree cannot be used for this name. -/
public def cannotUse (s : Subtree) (n : GeneralName) : Option Rejection :=
  match compareSubtree s n with
  | .error r => some r
  | .ok _ => none

def excludedRejection (s : Subtree) (n : GeneralName) : Option Rejection :=
  match compareSubtree s n with
  | .error r => some r
  | .ok true => some .constraint
  | .ok false => none

/-- Whether a permitted subtree matches the name, trying them in order after `matched`. -/
def permittedMatch (n : GeneralName) : List Subtree → (matched : Bool) → Except Rejection Bool
  | [], matched => .ok matched
  | s :: ss, matched =>
    -- OpenSSL deviates from RFC 5280 §4.2.1.10: it stops comparing at the first permitted subtree
    -- that matches, so a subtree after it that it cannot compare does not fail the name.
    if matched then (if s.minimumOrMaximum then .error .constraint else permittedMatch n ss true)
    else (compareSubtree s n).bind (permittedMatch n ss)

/-- Why the subtrees reject one name, if they do. -/
def nameRejection (subtrees : List Subtree) (n : GeneralName) : Option Rejection :=
  let applying := subtrees.filter (selects · n)
  let permitted := applying.filter (!·.excluded)
  match permittedMatch n permitted false with
  | .error r => some r
  | .ok matched =>
    if !permitted.isEmpty && !matched then some .constraint
    else (applying.filter (·.excluded)).findSome? fun s =>
      excludedRejection s n

/-- The rejection of the first name that the subtrees reject, if there is one. An extension
without subtrees, which §4.2.1.10 does not let CAs issue, accepts every name. -/
public def nameConstraintsCheck (subtrees : List Subtree) (names : List GeneralName) :
    Option Rejection :=
  -- Unspecified in RFC 5280 §4.2.1.10; OpenSSL's choice.
  names.findSome? (nameRejection subtrees)

end Spec.NameConstr
