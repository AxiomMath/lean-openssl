module

public import Implementation
public import tls.Connection

/-!
# The spec

This file defines correctness for a TLS 1.3 client. Its observable results, and the events that
it reports (the server's messages it took in, its failure), must agree with the calls in
`tls/Connection.lean`. Those calls build on the protocol and cryptographic definitions.
The general definitions of an implementation and its correctness come from the spec framework.

Sources: none
-/

namespace Spec.TlsConn

/-- A program with the spec's configs, calls, results and events. -/
public abbrev Implementation := Spec.Implementation Config Call Result Event

/-- The spec, with the primary DRBG at `primaryDrbgAddress`. -/
@[expose] public def spec (primaryDrbgAddress : Vector UInt8 4) : Implementation where
  State := State
  setup := setup primaryDrbgAddress
  step := step primaryDrbgAddress
  extractEvents := State.events

/-- An implementation, with the proof that its results and events are the spec's where the spec
ends, with the primary DRBG at one address. -/
public abbrev VerifiedImplementation (primaryDrbgAddress : Vector UInt8 4) :=
  Spec.VerifiedImplementation (spec primaryDrbgAddress)

end Spec.TlsConn
