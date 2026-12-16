module

public import HostComp

/-!
# Partial

`PartialComp` is a computation that either returns or loops infinitely.
-/

namespace Spec

/-- A value, or `loops`: a loop that does not end. -/
public inductive Partial (α : Type) where
  /-- The value `a`. -/
  | done (a : α)
  /-- A loop that does not end. -/
  | loops
  deriving @[expose] DecidableEq, Repr

public instance : Monad Partial where
  pure := .done
  bind
    | .done a, f => f a
    | .loops, _ => .loops

/-- A computation in `m` that may not end. -/
@[expose] public def PartialT (m : Type → Type) (α : Type) : Type := m (Partial α)

/-- The computation in `m` that `c` is. -/
@[expose] public def PartialT.run {m : Type → Type} {α : Type} (c : PartialT m α) :
    m (Partial α) :=
  c

public instance {m : Type → Type} [Monad m] : Monad (PartialT m) where
  pure a := pure (f := m) (.done a)
  bind c f := bind (m := m) c fun
    | .done a => f a
    | .loops => pure (f := m) .loops

public instance {m : Type → Type} [Monad m] : MonadLift m (PartialT m) where
  monadLift c := bind (m := m) c fun a => pure (f := m) (.done a)

/-- A computation that asks the host and may not end. -/
public abbrev PartialComp : Type → Type := PartialT HostComp

/-- A loop that does not end. -/
public def loops {m : Type → Type} [Monad m] {α : Type} : PartialT m α :=
  pure (f := m) .loops

end Spec
