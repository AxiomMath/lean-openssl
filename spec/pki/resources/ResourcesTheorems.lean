module

public import Resources
import all Resources
import all Endian
import all Asn1

/-!
# X.509 extensions for IP addresses and AS identifiers: examples for `Resources.lean`

Sources of the examples: [RFC 3779](https://www.rfc-editor.org/rfc/rfc3779) §2.2.3.8 (the
encodings of prefixes) and §2.2.3.9 (a range).
-/

namespace Spec.Resources

/-! ## Examples -/

-- §2.2.3.8: 10.0.0.0/8 is `03 02 00 0A`, 10.5.0.4/32 is `03 05 00 0A 05 00 04`; §2.2.3.9: the
-- range 10.5.0.0 to 10.5.255.255 is the prefix 10.5.0.0/16, so not canonical as a range.
example :
    let pfx (unused : Fin (Spec.Asn1.maxUnusedBits + 1)) (bytes : List UInt8) : AddressOrRange :=
      .addressPrefix ⟨unused, bytes⟩
    bounds 4 (pfx 0 [10]) = some (0x0A000000, 0x0AFFFFFF) ∧
      bounds 4 (pfx 0 [10, 5, 0, 4]) = some (0x0A050004, 0x0A050004) ∧
      addressesCanonical 4 [pfx 0 [10, 5], pfx 0 [10, 7]] ∧
      !addressesCanonical 4 [.addressRange ⟨0, [10, 5, 0, 0]⟩ ⟨0, [10, 5, 255, 255]⟩] ∧
      !addressesCanonical 4 [pfx 0 [10, 5], pfx 0 [10, 6]] := by
  decide

-- A path: the end-entity certificate's addresses must be in its issuer's, and the trust anchor
-- may not inherit.
example :
    let family (choice : Choice AddressOrRange) : AddressFamily := ⟨[0, 1], choice⟩
    let blocks (bytes : List UInt8) := [family (.items [.addressPrefix ⟨0, bytes⟩])]
    addressesValid [some (blocks [10, 5]), some (blocks [10])] = .valid ∧
      addressesValid [some (blocks [10]), some (blocks [10, 5])] = .invalid ∧
      addressesValid [some [family .inherit], some (blocks [10])] = .valid ∧
      addressesValid [some (blocks [10]), none] = .invalid ∧
      addressesValid [some [family .inherit], some [family .inherit]] = .invalid ∧
      addressesValid [none, some (blocks [10, 5]), some (blocks [11])] = .valid := by
  decide

-- An `addressFamily` of one octet that inherits, under an issuer without the extension: OpenSSL
-- fails without a reason.
example : addressesValid [some [⟨[0], .inherit⟩], none] = .unexplained := by decide

end Spec.Resources
