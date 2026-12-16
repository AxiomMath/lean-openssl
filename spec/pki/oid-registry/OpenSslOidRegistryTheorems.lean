module

import all OpenSslOidRegistry
import all OpenSslOidTable
import all Asn1

/-!
# The object identifiers that OpenSSL knows: examples

Sources: none
-/

namespace Spec.OpenSslOidRegistry

/-! ## Examples -/

/-- `subjectAltName` and `rsaEncryption` have a NID; `1.2.3.4` and the empty identifier have
none. -/
example : knownOid [2, 5, 29, 17] ∧ knownOid [1, 2, 840, 113549, 1, 1, 1] ∧
    !knownOid [1, 2, 3, 4] ∧ !knownOid [] := by decide +kernel

end Spec.OpenSslOidRegistry
