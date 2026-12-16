import Audit
import TlsReference

#spec_packages axm_spec
#theory_packages theory_primefield theory_ecgroup theory_ntt
#assert_spec_module Spec
#assert_implementation TlsReference.verified : (primaryDrbgAddress : Vector UInt8 4) →
    Spec.TlsConn.VerifiedImplementation primaryDrbgAddress
