module

public import Machine.Proofs.Lib.Size

@[expose] public section

namespace Machine.Lib

open Stmt

def powModBody (m tmp : Nat) : Stmt :=
  let x := tmp; let r := tmp + 1; let e := tmp + 2; let t := tmp + 3; let two := tmp + 4
  seqs [.op t .mod [e, two], .ite t (seqs [.op r .mul [r, x], .op r .mod [r, m]]) .skip,
    .op x .mul [x, x], .op x .mod [x, m], .op e .div [e, two]]

def powMod (dst a b m tmp : Nat) : Stmt :=
  let x := tmp; let r := tmp + 1; let e := tmp + 2; let t := tmp + 3
  let two := tmp + 4; let one := tmp + 5; let z := tmp + 6
  seqs [.const z (.num 0), .const one (.num 1), .const two (.num 2),
    .op x .mod [a, m], .op r .mod [one, m], .op e .add [b, z],
    .loop e e (powModBody m tmp),
    .op dst .add [r, z]]

def powModCost (sa sb sm : Nat) : Nat :=
  (sa + 1) * (sm + 1) + 80 * (sb + 1) * (sb + 1 + (sm + 1) ^ 2)

def powModBitsCost (sa sb bb sm : Nat) : Nat :=
  (sa + 1) * (sm + 1) + bb * (6 * (sm + 1) ^ 2 + 4 * sb + 6) + 2 * sb + 4 * sm + 20

def bitsBody (tmp : Nat) : Stmt :=
  seqs [.op tmp .div [tmp, tmp + 2], .op (tmp + 1) .add [tmp + 1, tmp + 3]]

def bits (dst a tmp : Nat) : Stmt :=
  let e := tmp; let n := tmp + 1; let two := tmp + 2; let one := tmp + 3; let z := tmp + 4
  seqs [.const z (.num 0), .const one (.num 1), .const two (.num 2), .const n (.num 0),
    .op e .add [a, z],
    .loop e e (bitsBody tmp),
    .op dst .add [n, z]]

def bitsCost (sa : Nat) : Nat := 80 * (sa + 1) ^ 2

def gcdBody (tmp : Nat) : Stmt :=
  seqs [.op (tmp + 2) .mod [tmp, tmp + 1], .op tmp .add [tmp + 1, tmp + 3],
    .op (tmp + 1) .add [tmp + 2, tmp + 3]]

def gcd (dst a b tmp : Nat) : Stmt :=
  let r0 := tmp; let r1 := tmp + 1; let u := tmp + 2; let z := tmp + 3
  seqs [.const z (.num 0), .op r0 .add [a, z], .op r1 .add [b, z],
    .loop r1 r1 (gcdBody tmp),
    .op dst .add [r0, z]]

def gcdCost (sa sb : Nat) : Nat := 60 * (sa + sb + 1) ^ 3

def invLoop (M : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, t0, _ => t0
  | k + 1, r0, r1, t0, t1 =>
    if r1 = 0 then t0 else invLoop M k r1 (r0 % r1) t1 ((t0 + M - r0 / r1 * t1 % M) % M)

def euclidInv (A M : Nat) : Nat := invLoop M M M (A % M) 0 (1 % M)

def modInvBody (m tmp : Nat) : Stmt :=
  let r0 := tmp; let r1 := tmp + 1; let t0 := tmp + 2; let t1 := tmp + 3; let q := tmp + 4
  let u := tmp + 5; let v := tmp + 6; let z := tmp + 7
  seqs [.op q .div [r0, r1], .op u .mod [r0, r1], .op r0 .add [r1, z],
      .op r1 .add [u, z], .op v .mul [q, t1], .op v .mod [v, m], .op u .add [t0, m],
      .op u .sub [u, v], .op u .mod [u, m], .op t0 .add [t1, z], .op t1 .add [u, z]]

def modInv (dst a m tmp : Nat) : Stmt :=
  let r0 := tmp; let r1 := tmp + 1; let t0 := tmp + 2; let t1 := tmp + 3; let q := tmp + 4
  let u := tmp + 5; let v := tmp + 6; let z := tmp + 7; let one := tmp + 8
  seqs [.const z (.num 0), .const one (.num 1), .op r0 .add [m, z], .op r1 .mod [a, m],
    .const t0 (.num 0), .op t1 .mod [one, m],
    .loop m r1 (modInvBody m tmp),
    .op dst .add [t0, z]]

def modInvCost (sa sm : Nat) : Nat := (sa + 1) * (sm + 1) + 400 * (sm + 1) ^ 3

end Machine.Lib
