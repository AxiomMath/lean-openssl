module

public import IntegerEncoding
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.SimSemantics.Append.Core

/-! # A machine for reductions

A reduction is a `Prog`: plain data, built from the steps below. It can use its inputs and the
adversary only through these steps, so it cannot compute anything for free. Each step adds its
price to `State.cost`. A price depends on the octets that the step reads and writes, and it is at
least the octets that the step writes.

What to check:
* `Prog.size` counts every statement and the size of every constant.
* A standard algorithm does each step in time at most a constant factor times its price:
  `Op.price` for operations and `linear` for the other steps. A table access takes time linear in
  the key and the value, for example with a trie.
* `exec` makes every step pay.
* `run` runs the adversary once for each `call`, and `State.calls` counts the runs. It sends each
  query of the adversary to a handler, also its coin flips. `State.io` counts the octets that the
  adversary writes. -/

@[expose] public section

open OracleSpec OracleComp

namespace Machine

inductive Val
  | num (n : Nat)
  | bytes (b : List UInt8)
  deriving DecidableEq

def Val.toNat : Val → Nat
  | .num n => n
  | _ => 0

def Val.toBytes : Val → List UInt8
  | .bytes b => b
  | _ => []

/-- The octets of a number or of a byte string. -/
def Val.size : Val → Nat
  | .num n => (Spec.Modarith.bits n + 7) / 8
  | .bytes b => b.length

inductive Op
  | add | sub | mul | div | mod | lt | eq
  | length | append | take | drop | xor | i2osp | os2ip

def Op.eval : Op → List Val → Val
  | .add, [a, b] => .num (a.toNat + b.toNat)
  | .sub, [a, b] => .num (a.toNat - b.toNat)
  | .mul, [a, b] => .num (a.toNat * b.toNat)
  | .div, [a, b] => .num (a.toNat / b.toNat)
  | .mod, [a, b] => .num (a.toNat % b.toNat)
  | .lt, [a, b] => .num (if a.toNat < b.toNat then 1 else 0)
  | .eq, [a, b] => .num (if a = b then 1 else 0)
  | .length, [a] => .num a.toBytes.length
  | .append, [a, b] => .bytes (a.toBytes ++ b.toBytes)
  | .take, [k, a] => .bytes (a.toBytes.take k.toNat)
  | .drop, [k, a] => .bytes (a.toBytes.drop k.toNat)
  | .xor, [a, b] => .bytes (List.zipWith (· ^^^ ·) a.toBytes b.toBytes)
  | .i2osp, [x, k] => .bytes ((Spec.Modarith.i2osp x.toNat k.toNat).getD [])
  | .os2ip, [a] => .num (Spec.Modarith.os2ip a.toBytes)
  | _, _ => .num 0

/-- The price of a step whose inputs and output have these sizes in octets. -/
def linear (ins : List Nat) (out : Nat) : Nat := ins.sum + out + 1

/-- The price of an operation whose inputs and output have these sizes in octets. -/
def Op.price : Op → List Nat → Nat → Nat
  | .mul, [a, b], _ | .div, [a, b], _ | .mod, [a, b], _ => (a + 1) * (b + 1)
  | _, ins, out => linear ins out

inductive Stmt
  | skip
  | seq (first second : Stmt)
  | const (dst : Nat) (v : Val)
  | op (dst : Nat) (o : Op) (args : List Nat)
  /-- A uniform number below `bound`, or 0 when `bound` is 0. -/
  | sample (dst bound : Nat)
  /-- `cond` holds unless it is the number 0. -/
  | ite (cond : Nat) (yes no : Stmt)
  /-- Run `body` while `cond` holds, at most `fuel` times. `fuel` is read once. -/
  | loop (fuel cond : Nat) (body : Stmt)
  /-- The value for this key in table `tab`, or the number 0. -/
  | lookup (dst tab key : Nat)
  /-- Map `key` to `val` in table `tab`. -/
  | insert (tab key val : Nat)
  /-- Run the adversary on the values of `args`, and write its outputs to `dsts`. -/
  | call (args dsts : List Nat)

/-- One for each statement and register name, plus the size of each constant. -/
def Stmt.size : Stmt → Nat
  | .seq a b => a.size + b.size
  | .ite _ a b => 1 + a.size + b.size
  | .loop _ _ body => 1 + body.size
  | .const _ v => 1 + v.size
  | .op _ _ args => 1 + args.length
  | .call args dsts => 1 + args.length + dsts.length
  | _ => 1

/-- Register 0 answers the queries of the adversary: a query to oracle `i` writes its input to
register 0, runs `handlers[i]`, and returns register 0. -/
structure Prog where
  handlers : List Stmt
  main : Stmt

def Prog.size (p : Prog) : Nat := (p.handlers.map Stmt.size).sum + p.main.size

structure State where
  /-- The registers of the machine. They are indexed absolutely in the program. -/
  regs : Nat → Val
  tables : Nat → Val → Option Val
  /-- The prices of all steps so far. -/
  cost : Nat
  /-- The octets that the adversary writes. -/
  io : Nat
  /-- The runs of the adversary. -/
  calls : Nat

abbrev M := StateT State ProbComp

def pay (c : Nat) : M Unit := modify fun s => { s with cost := s.cost + c }

def read (r : Nat) : M Val := return (← get).regs r

def write (r : Nat) (v : Val) : M Unit :=
  modify fun s => { s with regs := Function.update s.regs r v }

/-- Pay `price` for the inputs `ins` and the output `out`, then write `out` to `dst`. -/
def emit (dst : Nat) (ins : List Val) (out : Val) (price := linear) : M Unit := do
  pay (price (ins.map Val.size) out.size)
  write dst out

def loopAux (cond : Nat) (body : M Unit) : Nat → M Unit
  | 0 => pure ()
  | k + 1 => do
    pay 1
    if (← read cond) ≠ .num 0 then
      body
      loopAux cond body k

/-- Run a statement. `adversary` runs the adversary on its inputs. -/
def exec (adversary : List Val → M (List Val)) : Stmt → M Unit
  | .skip => pay 1
  | .seq s t => do exec adversary s; exec adversary t
  | .const dst v => emit dst [] v
  | .op dst o args => do
    let ins ← args.mapM read
    emit dst ins (o.eval ins) o.price
  | .sample dst bound => do
    let b ← read bound
    let x ← ($[0..b.toNat - 1] : ProbComp _)
    emit dst [b] (.num x.val)
  | .ite cond yes no => do
    pay 1
    if (← read cond) ≠ .num 0 then exec adversary yes else exec adversary no
  | .loop fuel cond body => do
    pay 1
    loopAux cond (exec adversary body) (← read fuel).toNat
  | .lookup dst tab key => do
    let k ← read key
    emit dst [k] (((← get).tables tab k).getD (.num 0))
  | .insert tab key val => do
    let k ← read key
    let v ← read val
    pay (linear [k.size, v.size] 0)
    modify fun s =>
      { s with tables := Function.update s.tables tab (Function.update (s.tables tab) k (some v)) }
  | .call args dsts => do
    let ins ← args.mapM read
    modify fun s => { s with calls := s.calls + 1 }
    let outs ← adversary ins
    pay (linear (ins.map Val.size) (outs.map Val.size).sum)
    for (d, v) in dsts.zip outs do write d v

/-- The query `(i, x)` asks oracle `i` about `x`. -/
abbrev Oracles := Nat × Val →ₒ Val

abbrev Adversary := List Val → OracleComp Oracles (List Val)

/-- Answer a query of the adversary with a handler. A query counts at least one octet. -/
def answer (handlers : List Stmt) (q : Nat × Val) : M Val := do
  modify fun s => { s with io := s.io + q.2.size + 1 }
  write 0 q.2
  exec (fun _ => pure []) (handlers.getD q.1 .skip)
  read 0

def runAdversary (handlers : List Stmt) (adv : Adversary) (ins : List Val) : M (List Val) := do
  let outs ← simulateQ (answer handlers) (adv ins)
  modify fun s => { s with io := s.io + (outs.map Val.size).sum }
  return outs

def start (inputs : List Val) : State where
  regs r := inputs.getD r (.num 0)
  tables _ _ := none
  cost := 0
  io := 0
  calls := 0

/-- Run the program from state `s`. Return register 0 and the final state. -/
def runFrom (p : Prog) (adv : Adversary) (s : State) : ProbComp (Val × State) := do
  let ((), s) ← (exec (runAdversary p.handlers adv) p.main).run s
  return (s.regs 0, s)

/-- Run the program on `inputs`, which start in registers 0, 1, …. Return register 0 and the
final state. -/
def run (p : Prog) (adv : Adversary) (inputs : List Val) : ProbComp (Val × State) :=
  runFrom p adv (start inputs)

/-! ## Oracles for adversaries -/

/-- Coin flips, from oracle 0. -/
def coins : QueryImpl unifSpec (OracleComp Oracles) := fun n => do
  let a ← query (spec := Oracles) (0, .num n)
  return ⟨a.toNat % (n + 1), Nat.mod_lt _ n.succ_pos⟩

/-- Byte strings, from oracle `i`. -/
def bytesOracle (i : Nat) : QueryImpl (List UInt8 →ₒ List UInt8) (OracleComp Oracles) :=
  fun x => Val.toBytes <$> query (spec := Oracles) (i, .bytes x)

end Machine
