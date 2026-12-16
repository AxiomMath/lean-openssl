module

public import CertMatch
import all Byte
import all CertMatch

/-!
# Service identity in TLS: theorems and examples for `CertMatch.lean`

Sources:
- Examples: §6.1.2, §6.3, [§7.1](https://www.rfc-editor.org/rfc/rfc9525#section-7.1)
-/

namespace Spec.CertMatch

/-! ## Examples -/

open Spec.Byte (asciiCaseFoldLower isAsciiAlphaNum dot)

-- §6.1.2, example 1, and §6.3: the DNS-ID `www.bigcompany.example` matches, in any case;
-- `web.bigcompany.example` is rejected.
example :
    checkServiceIdentity [⟨.dnsId, "www.bigcompany.example".toUTF8.toList⟩]
        (.dnsId "www.bigcompany.example".toUTF8.toList) = true
    ∧ checkServiceIdentity [⟨.dnsId, "www.bigcompany.example".toUTF8.toList⟩]
        (.dnsId "WWW.BigCompany.Example".toUTF8.toList) = true
    ∧ checkServiceIdentity [⟨.dnsId, "web.bigcompany.example".toUTF8.toList⟩]
        (.dnsId "www.bigcompany.example".toUTF8.toList) = false := by
  decide +kernel

-- §6.1.2, example 2: the IP-IDs 192.0.2.107 and 2001:db8::abcd match the `iPAddress` entry with
-- their octets, and not a `dNSName` with their text.
example :
    checkServiceIdentity [⟨.ipId, [192, 0, 2, 107]⟩] (.ipId [192, 0, 2, 107]) = true
    ∧ checkServiceIdentity
        [⟨.ipId, [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xab, 0xcd]⟩]
        (.ipId [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xab, 0xcd]) = true
    ∧ checkServiceIdentity [⟨.dnsId, "192.0.2.107".toUTF8.toList⟩] (.ipId [192, 0, 2, 107])
        = false := by
  decide +kernel

-- §6.3 and §7.1, with the deviations of OpenSSL.
example :
    domainNameMatches "*.bigcompany.example".toUTF8.toList "www.bigcompany.example".toUTF8.toList
    ∧ !domainNameMatches "*.bigcompany.example".toUTF8.toList "bigcompany.example".toUTF8.toList
    ∧ !domainNameMatches "*.bigcompany.example".toUTF8.toList
        "a.b.bigcompany.example".toUTF8.toList
    ∧ !domainNameMatches "*.*.bigcompany.example".toUTF8.toList
        "a.b.bigcompany.example".toUTF8.toList
    ∧ !domainNameMatches "www.*.example".toUTF8.toList
        "www.bigcompany.example".toUTF8.toList
    ∧ domainNameMatches "w*.bigcompany.example".toUTF8.toList
        "www.bigcompany.example".toUTF8.toList
    ∧ domainNameMatches "*w.bigcompany.example".toUTF8.toList
        "www.bigcompany.example".toUTF8.toList
    ∧ domainNameMatches "w*.bigcompany.example".toUTF8.toList "w.bigcompany.example".toUTF8.toList
    ∧ !domainNameMatches "w*w.bigcompany.example".toUTF8.toList
        "www.bigcompany.example".toUTF8.toList
    ∧ !domainNameMatches "a-*.bigcompany.example".toUTF8.toList
        "a-b.bigcompany.example".toUTF8.toList
    ∧ !domainNameMatches "x*.bigcompany.example".toUTF8.toList
        "xn--a.bigcompany.example".toUTF8.toList
    ∧ domainNameMatches "*.bigcompany.example".toUTF8.toList
        "xn--a.bigcompany.example".toUTF8.toList
    ∧ !domainNameMatches "*.example".toUTF8.toList "www.example".toUTF8.toList
    ∧ !domainNameMatches "*".toUTF8.toList "example".toUTF8.toList := by
  decide +kernel

-- Labels are compared, not strings: a suffix does not match.
example : !domainNameMatches "example.com".toUTF8.toList "notexample.com".toUTF8.toList := by
  decide +kernel

-- OpenSSL: reference identifiers with a leading `.` or with `_`.
example :
    domainNameMatches "www.example.com".toUTF8.toList ".example.com".toUTF8.toList
    ∧ domainNameMatches "*.example.com".toUTF8.toList ".example.com".toUTF8.toList
    ∧ domainNameMatches ".example.com".toUTF8.toList ".example.com".toUTF8.toList
    ∧ !domainNameMatches "example.com".toUTF8.toList ".example.com".toUTF8.toList
    ∧ domainNameMatches "a_b.example.com".toUTF8.toList "a_b.example.com".toUTF8.toList
    ∧ !domainNameMatches "*.example.com".toUTF8.toList "a_b.example.com".toUTF8.toList := by
  decide +kernel

-- The reference identifiers that OpenSSL accepts.
example :
    !isReferenceName [] ∧ !isReferenceName "www.example.com.".toUTF8.toList
    ∧ !isReferenceName "www..example.com".toUTF8.toList
    ∧ !isReferenceName "*.example.com".toUTF8.toList
    ∧ !isReferenceName "-a.example".toUTF8.toList
    ∧ !isReferenceName (List.replicate 64 'a'.toUInt8)
    ∧ isReferenceName (List.replicate 63 'a'.toUInt8)
    ∧ !isReferenceName ((List.replicate 127 "a.".toUTF8.toList).flatten ++ "aaa".toUTF8.toList)
    ∧ isReferenceName ((List.replicate 127 "a.".toUTF8.toList).flatten ++ "aa".toUTF8.toList)
    ∧ !isReferenceName "a".toUTF8.toList
    ∧ isReferenceName "a_b.example".toUTF8.toList ∧ isReferenceName ".example.com".toUTF8.toList
    ∧ !(ReferenceIdentifier.ipId [192, 0, 2, 107, 0]).isValid := by
  decide +kernel

-- An entry of another type, and no entry at all, match nothing.
example :
    checkServiceIdentity [⟨.other, "www.bigcompany.example".toUTF8.toList⟩]
        (.dnsId "www.bigcompany.example".toUTF8.toList) = false
    ∧ checkServiceIdentity [] (.dnsId "www.bigcompany.example".toUTF8.toList) = false := by
  decide +kernel

end Spec.CertMatch
