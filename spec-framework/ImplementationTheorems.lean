module

public import Implementation
import all Implementation
import all HostComp
import all Partial

/-!
# Theorems on implementations
-/

namespace Spec

/-- The results of a run: the setup, then the calls. -/
public theorem Implementation.results_eq {Config Call Result Event : Type}
    (impl : Implementation Config Call Result Event) (cfg : Config) (host : Host) (calls : List Call) :
    impl.results cfg host calls = (do
      let state ← (impl.setup cfg).run.run (host 0)
      let (_, results) ← calls.zipIdx.foldlM (init := (state, [])) fun (st, results) (call, i) => do
        let (st, result) ← (impl.step st call).run.run (host (i + 1))
        pure (st, results ++ [result])
      pure results) := by
  unfold Implementation.results Implementation.run
  cases (impl.setup cfg).run.run (host 0) with
  | loops => rfl
  | done s =>
    simp only [bind, Functor.map]
    generalize List.foldlM (m := Partial) _ (s, []) calls.zipIdx = x
    cases x <;> rfl

/-- The results of a run that ends with `results` and `events`. -/
public theorem Implementation.results_of_run {Config Call Result Event : Type}
    {impl : Implementation Config Call Result Event} {cfg : Config} {host : Host} {calls : List Call}
    {results : List Result} {events : List Event}
    (h : impl.run cfg host calls = .done (results, events)) :
    impl.results cfg host calls = .done results := by
  rw [Implementation.results, h]; rfl

/-- The events of a run that ends with `results` and `events`. -/
public theorem Implementation.events_of_run {Config Call Result Event : Type}
    {impl : Implementation Config Call Result Event} {cfg : Config} {host : Host} {calls : List Call}
    {results : List Result} {events : List Event}
    (h : impl.run cfg host calls = .done (results, events)) :
    impl.events cfg host calls = .done events := by
  rw [Implementation.events, h]; rfl

/-- An implementation without events ends with its results, and no events. -/
public theorem Implementation.run_of_results_empty {Config Call Result : Type}
    {impl : Implementation Config Call Result Empty} {cfg : Config} {host : Host} {calls : List Call}
    {results : List Result} (h : impl.results cfg host calls = .done results)
    (events : List Empty) : impl.run cfg host calls = .done (results, events) := by
  have he : events = [] := match events with | [] => rfl | e :: _ => e.elim
  subst he
  revert h
  unfold Implementation.results
  cases impl.run cfg host calls with
  | loops => intro h; cases h
  | done x =>
    obtain ⟨r, ev⟩ := x
    have : ev = [] := match ev with | [] => rfl | e :: _ => e.elim
    subst this
    intro h
    cases h
    rfl

end Spec
