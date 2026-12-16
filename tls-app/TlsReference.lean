module

public import Spec
import ImplementationTheorems

/-!
# TLS reference implementation

The TLS 1.3 client of spec/tls: the spec's code, compiled.
-/

namespace TlsReference

open Spec.TlsConn

/-- Run the TLS client spec with the supplied primary DRBG address. -/
public def verified (primaryDrbgAddress : Vector UInt8 4) : VerifiedImplementation primaryDrbgAddress where
  impl := spec primaryDrbgAddress
  correct _ _ _ _ _ _ h := h

end TlsReference
