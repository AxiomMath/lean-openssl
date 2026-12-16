module

public import Algorithms.Keys
import all Algorithms.Hashes
import all Algorithms.Signatures
import all Algorithms.Keys
import all RsaVerify
import all MlDsa
import all SlhDsa
import all Asn1

/-!
# Certificate algorithm identifiers: theorems and examples for `Algorithms/`

Sources:
- Examples: ML-DSA and SLH-DSA identifiers in [RFC 9881 §2](https://www.rfc-editor.org/rfc/rfc9881#section-2)
  and [RFC 9909 §3](https://www.rfc-editor.org/rfc/rfc9909#section-3), and Ed25519 in
  [RFC 8410 §3](https://www.rfc-editor.org/rfc/rfc8410#section-3).
-/

namespace Spec.Algorithms

/-! ## Theorems -/

/-- `ofOid?` gives back each algorithm from its OID: no two have the same OID. -/
public theorem ofOid?_oid :
    (∀ h ∈ HashAlgorithm.all, HashAlgorithm.ofOid? h.oid = some h) ∧
      (∀ s ∈ SignatureAlgorithm.all, s.oid.bind SignatureAlgorithm.ofOid? = some s) ∧
      ∀ k ∈ KeyAlgorithm.all, k.oid.bind KeyAlgorithm.ofOid? = some k := by
  decide +kernel

/-! ## Examples -/

-- RFC 9881 §2: the DER contents of `id-ml-dsa-44` and `id-ml-dsa-87`; RFC 9909 §3:
-- `id-slh-dsa-sha2-128s` is `sigAlgs 20`. NIST assigns `sigAlgs 32` to HashML-DSA-44
-- with SHA-512, which [RFC 9881 §8.3](https://www.rfc-editor.org/rfc/rfc9881#section-8.3) excludes from PKIX.
example : (SignatureAlgorithm.mlDsa Spec.Fips204.ML_DSA_44).oid.map Spec.Asn1.encodeOid =
      some [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x11]
    ∧ (SignatureAlgorithm.mlDsa Spec.Fips204.ML_DSA_87).oid.map Spec.Asn1.encodeOid =
      some [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x13]
    ∧ SignatureAlgorithm.ofOid? [2, 16, 840, 1, 101, 3, 4, 3, 20] =
      some (.slhDsa Spec.SlhDsa.SLH_DSA_SHA2_128s)
    ∧ SignatureAlgorithm.ofOid? [2, 16, 840, 1, 101, 3, 4, 3, 32] = none
    ∧ KeyAlgorithm.ofOid? [2, 16, 840, 1, 101, 3, 4, 3, 18] = some (.mlDsa Spec.Fips204.ML_DSA_65)
    ∧ KeyAlgorithm.ofOid? [1, 3, 101, 112] = some .ed25519 := by
  decide +kernel

end Spec.Algorithms
