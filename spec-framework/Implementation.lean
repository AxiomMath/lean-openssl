module

public import Partial
public import Assumptions

/-!
# Implementations

An implementation is a setup and step algorithm, with its own state type. The spec is itself an
implementation. A verified implementation is proven to give the spec's results where the spec
ends.
-/

namespace Spec

/-- A program with the configs `Config`, the calls `Call`, the results `Result`, and the events
`Event`: what the program reports about a run besides the results, for example the messages that
the server sent (none, unless it says otherwise). A statement can make no claim about the runs of
a spec with some events (`Assumptions`). -/
public structure Implementation (Config Call Result : Type) (Event : Type := Empty) where
  /-- The state type. -/
  State : Type
  /-- Given a config, produces the initial state. -/
  setup (cfg : Config) : PartialComp State
  /-- One call by the application. -/
  step (st : State) (call : Call) : PartialComp (State × Result)
  /-- The events up to the state `st`. -/
  extractEvents (st : State) : List Event := []

/-- The events of `impl`: its `Event`. -/
public abbrev Implementation.Event {Config Call Result Event : Type}
    (_ : Implementation Config Call Result Event) : Type :=
  Event

/-- Runs an implementation, given a config, a host, and a list of calls.
Returns the result of each call and the events of the last state, or `loops` if a part loops.
Part 0 is the setup, part `i + 1` call `i`. -/
public def Implementation.run {Config Call Result Event : Type}
    (impl : Implementation Config Call Result Event)
    (cfg : Config)
    (host : Host)
    (calls : List Call) :
    Partial (List Result × List Event) := do
  let state ← (impl.setup cfg).run.run (host 0)
  let (st, results) ← calls.zipIdx.foldlM (init := (state, [])) fun (st, results) (call, i) => do
    let (st, result) ← (impl.step st call).run.run (host (i + 1))
    pure (st, results ++ [result])
  pure (results, impl.extractEvents st)

/-- The results of a run: `run` without the events. -/
@[expose] public def Implementation.results {Config Call Result Event : Type}
    (impl : Implementation Config Call Result Event) (cfg : Config) (host : Host) (calls : List Call) :
    Partial (List Result) :=
  Prod.fst <$> impl.run cfg host calls

/-- The events of a run: `run` without the results. -/
@[expose] public def Implementation.events {Config Call Result Event : Type}
    (impl : Implementation Config Call Result Event) (cfg : Config) (host : Host) (calls : List Call) :
    Partial (List Event) :=
  Prod.snd <$> impl.run cfg host calls

/-- An implementation, with the proof that where `spec` ends with results and events, it ends
with the same results and the same events, in the same order. -/
public structure VerifiedImplementation {Config Call Result Event : Type}
    (spec : Implementation Config Call Result Event) where
  /-- The implementation, which reports the spec's events. -/
  impl : Implementation Config Call Result Event
  /-- The runs that the proof covers: all of them, unless the implementation says otherwise. -/
  assumptions : Assumptions Config Call Result Event := fun _ _ _ _ _ => True
  /-- Where the spec ends with results and events that the assumptions cover, the implementation
  ends with the same results and events. -/
  correct : ∀ cfg host calls results events, assumptions cfg host calls results events →
    spec.run cfg host calls = .done (results, events) →
    impl.run cfg host calls = .done (results, events)

end Spec
