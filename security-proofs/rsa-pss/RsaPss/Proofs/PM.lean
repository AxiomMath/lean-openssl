module

public import RsaPss.KeyGeneration
public import RsaPss.Proofs.Forger
public import RsaVerify
public import Machine.Proofs.Lib
public import RsaPss.Proofs.MulPow
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.SimSemantics.Append.Core

@[expose] public section

open OracleSpec OracleComp Spec.Notation

namespace RsaPss.PM

open RsaPss.Proofs (Forger ForgerOracles)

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

def Val.size : Val → Nat
  | .num n => ⌈Spec.Modarith.bits n / 8⌉
  | .bytes b => b.length

inductive Op
  | add | sub | mul | div | mod | powMod | mulPowMod | gcd | modInv | lt | eq | bits
  | length | append | take | drop | xor | clearTop | i2osp | os2ip

def Op.eval : Op → List Val → Val
  | .add, [a, b] => .num (a.toNat + b.toNat)
  | .sub, [a, b] => .num (a.toNat - b.toNat)
  | .mul, [a, b] => .num (a.toNat * b.toNat)
  | .div, [a, b] => .num (a.toNat / b.toNat)
  | .mod, [a, b] => .num (a.toNat % b.toNat)
  | .powMod, [a, b, m] => .num (if m.toNat = 0 then 0 else Nat.powMod a.toNat b.toNat m.toNat)
  | .mulPowMod, [c, a, b, m] =>
    .num (if m.toNat = 0 then 0 else c.toNat * Nat.powMod a.toNat b.toNat m.toNat % m.toNat)
  | .gcd, [a, b] => .num (Nat.gcd a.toNat b.toNat)
  | .modInv, [a, m] => .num (Machine.Lib.euclidInv a.toNat m.toNat)
  | .lt, [a, b] => .num (if a.toNat < b.toNat then 1 else 0)
  | .eq, [a, b] => .num (if a = b then 1 else 0)
  | .bits, [a] => .num (Spec.Modarith.bits a.toNat)
  | .length, [a] => .num a.toBytes.length
  | .append, [a, b] => .bytes (a.toBytes ++ b.toBytes)
  | .take, [k, a] => .bytes (a.toBytes.take k.toNat)
  | .drop, [k, a] => .bytes (a.toBytes.drop k.toNat)
  | .xor, [a, b] => .bytes (List.zipWith (· ^^^ ·) a.toBytes b.toBytes)
  | .clearTop, [k, a] => .bytes (match a.toBytes with
      | [] => []
      | b :: rest => UInt8.ofNat (b.toNat % 2 ^ (8 - k.toNat)) :: rest)
  | .i2osp, [x, k] => .bytes ((Spec.Modarith.i2osp x.toNat k.toNat).getD [])
  | .os2ip, [a] => .num (Spec.Modarith.os2ip a.toBytes)
  | _, _ => .num 0

def linear (ins : List Nat) (out : Nat) : Nat := ins.sum + out + 1

def clearTopCost (k a : Nat) : Nat := 8 * (k + a) + 2000

def Op.price : Op → List Nat → Nat → Nat
  | .mul, [a, b], _ | .div, [a, b], _ | .mod, [a, b], _ => (a + 1) * (b + 1)
  | .gcd, [a, b], _ => Machine.Lib.gcdCost a b
  | .modInv, [a, m], _ => Machine.Lib.modInvCost a m + m + 4
  | .bits, [a], _ => Machine.Lib.bitsCost a
  | .clearTop, [k, a], _ => clearTopCost k a
  | _, ins, out => linear ins out

def Op.priceOf : Op → List Val → Nat
  | .powMod, [a, b, m] =>
    Machine.Lib.powModBitsCost a.size b.size (Spec.Modarith.bits b.toNat) m.size + m.size + 4
  | .mulPowMod, [c, a, b, m] =>
    Proofs.MulPow.mulPowCost c.size a.size b.size (Spec.Modarith.bits b.toNat) (Proofs.MulPow.popc b.toNat)
      m.size + m.size + 4
  | o, ins => o.price (ins.map Val.size) (o.eval ins).size

inductive Stmt
  | skip
  | seq (first second : Stmt)
  | const (dst : Nat) (v : Val)
  | op (dst : Nat) (o : Op) (args : List Nat)
  | sample (dst bound : Nat)
  | sampleBytes (dst len : Nat)
  | ite (cond : Nat) (yes no : Stmt)
  | loop (fuel cond : Nat) (body : Stmt)
  | lookup (dst : Nat) (tab : Nat) (key : Nat)
  | insert (tab : Nat) (key val : Nat)

def Stmt.size : Stmt → Nat
  | .seq a b => a.size + b.size
  | .ite _ a b => 1 + a.size + b.size
  | .loop _ _ body => 1 + body.size
  | .const _ v => 1 + v.size
  | _ => 1

structure Prog where
  hash : Stmt
  sign : Stmt
  setup : Stmt
  finish : Stmt

def Prog.size (p : Prog) : Nat := p.hash.size + p.sign.size + p.setup.size + p.finish.size

structure State where
  regs : Nat → Val
  tables : Nat → List UInt8 → Option (List UInt8)
  cost : Nat
  io : Nat

abbrev M := StateT State ProbComp

def pay (c : Nat) : M Unit := modify fun s => { s with cost := s.cost + c }

def read (r : Nat) : M Val := return (← get).regs r

def write (r : Nat) (v : Val) : M Unit :=
  modify fun s => { s with regs := Function.update s.regs r v }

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

def exec : Stmt → M Unit
  | .skip => pay 1
  | .seq s t => do exec s; exec t
  | .const dst v => emit dst [] v
  | .op dst o args => do
    let ins ← args.mapM read
    emit dst ins (o.eval ins) fun _ _ => o.priceOf ins
  | .sample dst bound => do
    let b ← read bound
    let x ← ($[0..b.toNat - 1] : ProbComp _)
    emit dst [b] (.num x.val)
  | .sampleBytes dst len => do
    let k ← read len
    let u ← ($ᵗ Vector UInt8 k.toNat : ProbComp _)
    emit dst [k] (.bytes u.toList) fun _ _ => Machine.Lib.sampleBytesCost k.toNat k.size
  | .ite cond yes no => do
    pay 1
    if (← read cond) ≠ .num 0 then exec yes else exec no
  | .loop fuel cond body => do
    pay 1
    loopAux cond (exec body) (← read fuel).toNat
  | .lookup dst tab key => do
    let k ← read key
    emit dst [k] (((← get).tables tab k.toBytes).elim (.num 0) .bytes) fun ins out =>
      3 * linear ins out
  | .insert tab key val => do
    let k ← read key
    let v ← read val
    pay (5 * linear [k.size, v.size] 0 + 10)
    modify fun s => { s with
      tables := Function.update s.tables tab fun k' =>
        (s.tables tab k').or (if k' = k.toBytes then some v.toBytes else none) }

def answer (proc : Stmt) (query : List UInt8) : M (List UInt8) := do
  modify fun s => { s with io := s.io + query.length }
  write 3 (.bytes query)
  exec proc
  let a ← read 4
  pay (2 * a.size + 2)
  return a.toBytes

def handlers (L : Nat) (p : Prog) : QueryImpl (ForgerOracles L) M :=
  let hashQuery : QueryImpl (List UInt8 →ₒ Vector UInt8 L) M := fun X => do
    let a ← answer p.hash X
    return Vector.ofFn fun i => a.getD i 0
  (QueryImpl.ofLift unifSpec M + hashQuery) + answer p.sign

def start (n e y : Nat) : State where
  regs r := if r = 0 then .num n else if r = 1 then .num e else if r = 2 then .num y else .num 0
  tables _ _ := none
  cost := 0
  io := 0

def run (L : Nat) (p : Prog) (forger : Forger L) (pk : PublicKey) (y : Nat) : ProbComp (Nat × State) := do
  let ((), s) ← (do
      pay (2 * ((Val.num pk.n).size + (Val.num pk.e).size + (Val.num y).size) + 4)
      exec p.setup
      let a ← read 0
      let b ← read 1
      let (msg, sig) ← simulateQ (handlers L p) (forger ⟨a.toNat, b.toNat⟩)
      modify fun s => { s with io := s.io + msg.length + sig.length }
      pay (linear [a.size, b.size] (msg.length + sig.length))
      write 3 (.bytes msg)
      write 4 (.bytes sig)
      exec p.finish
      let r ← read 5
      pay (2 * r.size + 2) : M Unit).run (start pk.n pk.e y)
  return ((s.regs 5).toNat, s)

end RsaPss.PM
