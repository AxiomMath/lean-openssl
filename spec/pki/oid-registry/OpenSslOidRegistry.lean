module

public import Asn1
import OpenSslOidTable

/-!
# OpenSSL's object identifier registry

Sources: none
-/

namespace Spec.OpenSslOidRegistry

/-- Whether the static OpenSSL registry assigns a number to this identifier. -/
public def knownOid (arcs : List Nat) : Bool := knownOids.contains (Spec.Asn1.encodeOid arcs)

end Spec.OpenSslOidRegistry
