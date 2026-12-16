module

/-!
# Computations that ask the host

A program that asks the host only for random bytes and the time.
-/

namespace Spec

/-- What a program asks its host: a random byte, or the time in nanoseconds since 1970. -/
public inductive HostOp where
  /-- A random byte. -/
  | randomByte
  /-- The time in nanoseconds since 1970. -/
  | clock
  deriving @[expose] DecidableEq

/-- What an operation returns. -/
public abbrev HostOp.Ret : HostOp → Type
  | .randomByte => UInt8
  | .clock => Nat

/-- The host's answers in one part of a run: `ans o k` to the `k`-th request `o`. -/
public abbrev Answers : Type := (o : HostOp) → (k : Nat) → o.Ret

/-- The host's answers in a run: `host i` in part `i` (the setup is part 0, call `i` part
`i + 1`). -/
public abbrev Host : Type := (i : Nat) → Answers

/-- A computation that asks the host. -/
public inductive HostComp (α : Type) where
  /-- The value `a`. -/
  | pure (a : α)
  /-- Ask the host `o`, then go on with `next`. -/
  | call (o : HostOp) (next : (r : o.Ret) → HostComp α)

public def HostComp.bind {α β : Type} : HostComp α → (α → HostComp β) → HostComp β
  | .pure a, f => f a
  | .call o next, f => .call o fun r => (next r).bind f

public instance : Monad HostComp where
  pure := HostComp.pure
  bind := HostComp.bind

/-- The time in seconds since 1970. -/
public def HostComp.now : HostComp Nat := .call .clock fun t => .pure (t / 10 ^ 9)

/-- `n` random bytes. -/
public def HostComp.randomBytes : (n : Nat) → HostComp (List UInt8)
  | 0 => pure []
  | n + 1 => do
    let b ← .call .randomByte pure
    let bs ← randomBytes n
    pure (b :: bs)

/-- The value of `c` with the answers `answers`, after `opCounter o` requests of each `o`, and the
number of requests of each operation after it. -/
public def HostComp.runFrom {α : Type}
    (answers : Answers)
    (opCounter : HostOp → Nat)
    (c : HostComp α) :
    α × (HostOp → Nat) :=
  match c with
  | .pure result => (result, opCounter)
  | .call op next =>
    (next (answers op (opCounter op))).runFrom answers fun o' =>
      if o' = op then opCounter op + 1 else opCounter o'

/-- The value of `c` in a part with the answers `ans`. -/
public def HostComp.run {α : Type} (ans : Answers) (c : HostComp α) : α :=
  (c.runFrom ans fun _ => 0).1

end Spec
