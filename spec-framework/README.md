# spec-framework

What an implementation of a spec is, and when it is verified: where the spec ends with results
and events, the implementation ends with the same results and the same events, in order.
`spec/Spec.lean` uses it for the TLS 1.3 client.

- `HostComp.lean`: computations that ask the host for random bytes and the time.
- `Partial.lean`: computations that may loop. A spec loops only where the program may not end,
  with a negligible chance (TLS: FIPS 203's key generation).
- `Assumptions.lean`: `Assumptions`, the runs that a proof covers: a condition on the config, the
  host, the calls and the spec's results and events. `Assumptions.ofList` is all assumptions of a
  list.
- `Implementation.lean`: `Implementation` (a setup, then one step per call; its events `Event`, a
  parameter, `Empty` by default), its `run` (the results and the events, and each part: `results`,
  `events`), and `VerifiedImplementation spec`, whose implementation reports the spec's events.
- `ImplementationTheorems.lean`: theorems on `run`, `results` and `events`.
- `Audit.lean`: the checks of a spec's modules and of a verified implementation.

## Use

```lean
import Implementation

-- The spec.
def mySpec : Spec.Implementation Config Call Result := …

-- An implementation, and the proof that where `mySpec` ends, it has the same results and events.
def myImpl : Spec.VerifiedImplementation mySpec where
  impl := …
  correct cfg host calls results events hmet hspec := …
```

In a checks file:

```lean
import Audit
import MyImpl

#spec_packages my_spec  -- the spec's packages, besides spec_framework
#assert_spec_module MySpec
#assert_implementation myImpl : Spec.VerifiedImplementation mySpec
```
