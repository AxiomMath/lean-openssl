module

public import RsaPss.Proofs.Compile.ClearTop

@[expose] public section

namespace RsaPss.Proofs.Compile

open Machine Machine.Lib

abbrev R : Nat := 400

abbrev tmp : Nat := R + 1

def toV : PM.Val → Val
  | .num n => .num n
  | .bytes b => .bytes b

def prim : PM.Op → Option Op
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | .mod => some .mod | .lt => some .lt | .eq => some .eq | .length => some .length
  | .append => some .append | .take => some .take | .drop => some .drop | .xor => some .xor
  | .i2osp => some .i2osp | .os2ip => some .os2ip
  | _ => none

def guard (dst m : Nat) (op : Stmt) : Stmt :=
  seqs [.const tmp (.num 0), .op (tmp + 1) .lt [tmp, m], .ite (tmp + 1) op (.op dst .add [tmp, tmp])]

def compileOp (d : Nat) (o : PM.Op) (args : List Nat) : Stmt :=
  match prim o with
  | some o' => .op (d + 1) o' (args.map (· + 1))
  | none =>
    match o, args with
    | .powMod, [a, b, m] =>
      guard (d + 1) (m + 1) (powMod (d + 1) (a + 1) (b + 1) (m + 1) (tmp + 2))
    | .mulPowMod, [c, a, b, m] =>
      guard (d + 1) (m + 1) (MulPow.mulPowMod (d + 1) (c + 1) (a + 1) (b + 1) (m + 1) (tmp + 2))
    | .modInv, [a, m] => guard (d + 1) (m + 1) (modInv (d + 1) (a + 1) (m + 1) (tmp + 2))
    | .gcd, [a, b] => gcd (d + 1) (a + 1) (b + 1) tmp
    | .bits, [a] => bits (d + 1) (a + 1) tmp
    | .clearTop, [k, a] => clearTop (d + 1) (k + 1) (a + 1) tmp
    | _, _ => .const (d + 1) (.num 0)

def compile : PM.Stmt → Stmt
  | .skip => .skip
  | .seq a b => .seq (compile a) (compile b)
  | .const d v => .const (d + 1) (toV v)
  | .op d o args => compileOp d o args
  | .sample d b => .sample (d + 1) (b + 1)
  | .sampleBytes d k => sampleBytes (d + 1) (k + 1) tmp
  | .ite c a b => .ite (c + 1) (compile a) (compile b)
  | .loop f c body => .loop (f + 1) (c + 1) (compile body)
  | .lookup d t k => seqs [.const tmp (.bytes []), .op (tmp + 1) .append [k + 1, tmp],
      .lookup (d + 1) (2 * t) (tmp + 1)]
  | .insert t k x => seqs [.const tmp (.bytes []), .op (tmp + 1) .append [k + 1, tmp],
      .op (tmp + 2) .append [x + 1, tmp], .lookup (tmp + 3) (2 * t + 1) (tmp + 1),
      .const (tmp + 4) (.num 0), .op (tmp + 5) .eq [tmp + 3, tmp + 4],
      .ite (tmp + 5) (seqs [.insert (2 * t) (tmp + 1) (tmp + 2), .const (tmp + 6) (.num 1),
        .insert (2 * t + 1) (tmp + 1) (tmp + 6)]) .skip]

def arityOk : PM.Op → Nat → Bool
  | .powMod, n => n == 3
  | .mulPowMod, n => n == 4
  | .modInv, n | .gcd, n | .clearTop, n => n == 2
  | .bits, n => n == 1
  | _, _ => true

def wf : PM.Stmt → Bool
  | .skip => true
  | .seq a b => wf a && wf b
  | .const d _ => decide (d < R)
  | .op d o args => decide (d < R) && args.all (· < R) && arityOk o args.length
  | .sample d b => decide (d < R) && decide (b < R)
  | .sampleBytes d k => decide (d < R) && decide (k < R)
  | .ite c a b => decide (c < R) && wf a && wf b
  | .loop f c body => decide (f < R) && decide (c < R) && wf body
  | .lookup d _ k => decide (d < R) && decide (k < R)
  | .insert _ k x => decide (k < R) && decide (x < R)

structure SimRel (sp : PM.State) (s : State) : Prop where
  regs : ∀ r < R, s.regs (r + 1) = toV (sp.regs r)
  vals : ∀ t k, s.tables (2 * t) (.bytes k) = (sp.tables t k).map .bytes
  marks : ∀ t k, s.tables (2 * t + 1) (.bytes k) = (sp.tables t k).map fun _ => .num 1

end RsaPss.Proofs.Compile
