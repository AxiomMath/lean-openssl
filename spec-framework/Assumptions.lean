module

public import HostComp

/-!
# Assumptions

The runs that a proof covers: a condition on the config, the host, the calls, and the spec's
results and events.
-/

namespace Spec

/-- The runs that a proof covers, with the configs `Config`, the calls `Call`, the results
`Result` and the events `Event`. -/
public abbrev Assumptions (Config Call Result Event : Type) : Type :=
  (cfg : Config) → (host : Host) → (calls : List Call) → (results : List Result) →
    (events : List Event) → Prop

/-- The assumptions of all elements of `l`. -/
@[expose] public def Assumptions.ofList {Config Call Result Event : Type}
    (l : List (Assumptions Config Call Result Event)) : Assumptions Config Call Result Event :=
  fun cfg host calls results events => ∀ a ∈ l, a cfg host calls results events

end Spec
