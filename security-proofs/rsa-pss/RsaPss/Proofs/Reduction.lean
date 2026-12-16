module

public import RsaPss.Signer
public import RsaPss.Proofs.Forger
import RsaVerify
import Mathlib.Data.Int.GCD
import Machine.Proofs.Lib.Arith
import VCVio.OracleComp.Constructions.SampleableType.Basic
import VCVio.OracleComp.SimSemantics.Append.Core

open OracleSpec OracleComp
open Spec.Notation Spec.Modarith Spec.RsaVerify
open RsaPss.Proofs (Forger)

namespace RsaPss

variable {m : Type → Type} [Monad m] {L : Nat}

def emsaPssVerifyWith (hash : List UInt8 → m (Vector UInt8 L)) (M EM : List UInt8)
    (emBits sLen : Nat) : m Bool := do
  let emLen := ⌈emBits / 8⌉
  if EM.length ≠ emLen then return false
  let mHash := (← hash M).toList
  if emLen < L + sLen + 2 then return false
  if EM.getLast? != some 0xbc then return false
  let maskedDB := EM.take (emLen - L - 1)
  let H := (EM.drop (emLen - L - 1)).take L
  let unused := 8 * emLen - emBits
  if clearLeftmostBits unused maskedDB != maskedDB then return false
  match ← (mgf1With hash H (emLen - L - 1)).run with
  | none => return false
  | some dbMask =>
    let DB := List.zipWith (· ^^^ ·) maskedDB dbMask
    let DB := clearLeftmostBits unused DB
    let psLen := emLen - L - sLen - 2
    if DB.take psLen != List.replicate psLen 0x00 || DB[psLen]? != some 0x01 then return false
    let salt := DB.drop (DB.length - sLen)
    let M' := (List.replicate 8 (0x00 : UInt8) ++ mHash) ++ salt
    let H' := (← hash M').toList
    return H == H'

def pssVerifyWith (hash : List UInt8 → m (Vector UInt8 L)) (n e : Nat) (M S : List UInt8)
    (sLen : Nat) : m Bool := do
  let modBits := bits n
  let k := modulusLength n
  let emLen := ⌈(modBits - 1) / 8⌉
  if k < S.length then return false
  let s := OS2IP(S)
  match rsavp1 n e s with
  | none => return false
  | some mRep =>
    match I2OSP(mRep, emLen) with
    | none => return false
    | some EM => emsaPssVerifyWith hash M EM (modBits - 1) sLen

local notation "Bytes" => List UInt8

namespace Reduction

def modInv (x m : Nat) : Nat := Machine.Lib.euclidInv x m

def invertByFactor (n e p y : Nat) : Nat :=
  let q := n / p
  Nat.powMod y (modInv e (Nat.lcm (p - 1) (q - 1))) n

def emLen (n : Nat) : Nat := ⌈(bits n - 1) / 8⌉
def maskLen (L n : Nat) : Nat := emLen n - L - 1
def mgfBlocks (L n : Nat) : Nat := ⌈maskLen L n / L⌉

def validRep (n y : Nat) : Bool :=
  decide (y < 2 ^ (bits n - 1)) && y % 256 == 0xbc

def isMPrime (L : Nat) (X : List UInt8) : Bool :=
  X.length == 2 * L + 8 && X.take 8 == List.replicate 8 0

def topBits (u : Nat) (b : UInt8) : UInt8 :=
  UInt8.ofNat (b.toNat / 2 ^ (8 - u) * 2 ^ (8 - u))

def sampleRep (n e c : Nat) : Nat → ProbComp (Option (Nat × Nat) × Nat)
  | 0 => pure (none, 0)
  | tries + 1 => do
    let x ← $[0..n - 1]
    let y := c * Nat.powMod x.val e n % n
    if validRep n y then pure (some (x.val, y), tries)
    else if validRep n (n - y) then pure (some ((n - x.val) % n, n - y), tries)
    else sampleRep n e c tries

def programWith (L n y : Nat) (salt u : List UInt8) :
    Vector UInt8 L × List (List UInt8 × Vector UInt8 L) :=
  let mLen := maskLen L n
  let B := mgfBlocks L n
  let EM := (I2OSP(y, emLen n)).getD []
  let maskedDB := EM.take mLen
  let h : Vector UInt8 L := Vector.ofFn fun i => EM.getD (mLen + i) 0
  let DB := List.replicate (emLen n - 2 * L - 2) (0 : UInt8) ++ [0x01] ++ salt
  let free := topBits (8 * emLen n - (bits n - 1)) (u.headD 0) ::
    List.replicate (mLen - 1) 0 ++ u.drop mLen
  let mask := List.zipWith (· ^^^ ·)
    (List.zipWith (· ^^^ ·) DB maskedDB ++ List.replicate (B * L - mLen) 0) free
  let blocks := (List.range B).map fun c =>
    (h.toList ++ (I2OSP(c, 4)).getD [], (Vector.ofFn fun i : Fin L => mask.getD (c * L + i) 0))
  (h, blocks)

def program (L n y : Nat) (salt : List UInt8) :
    ProbComp (Vector UInt8 L × List (List UInt8 × Vector UInt8 L)) := do
  let u ← ($ᵗ Vector UInt8 (mgfBlocks L n * L) : ProbComp _)
  return programWith L n y salt u.toList

abbrev Table (L : Nat) := List (List UInt8 × Vector UInt8 L × Option (Nat × Nat))

def lookup {L : Nat} (T : Table L) (X : List UInt8) : Option (Vector UInt8 L) :=
  (T.find? fun (input, _, _) => input = X).map fun (_, digest, _) => digest

def mgfEntries {L : Nat} (blocks : List (List UInt8 × Vector UInt8 L)) : Table L :=
  blocks.map fun (input, digest) => (input, digest, none)

variable (L : Nat) (n e yStar : Nat)

def hashImpl : QueryImpl (Bytes →ₒ Vector UInt8 L) (StateT (Table L × Nat) ProbComp) := fun X => do
  let (T, tries) ← get
  match lookup T X with
  | some h => pure h
  | none =>
    let (candidate, tries) ← (if isMPrime L X then sampleRep n e yStar tries
      else pure (none, tries) : ProbComp _)
    match candidate with
    | some (x, y) =>
      let (h, blocks) ← (program L n y (X.drop (L + 8)) : ProbComp _)
      set (T ++ [(X, h, some (x, y))] ++ mgfEntries blocks, tries)
      pure h
    | none =>
      let h ← ($ᵗ Vector UInt8 L : ProbComp _)
      set (T ++ [(X, h, none)], tries)
      pure h

def roImpl : QueryImpl (unifSpec + (Bytes →ₒ Vector UInt8 L)) (StateT (Table L × Nat) ProbComp) :=
  QueryImpl.ofLift unifSpec (StateT (Table L × Nat) ProbComp) + hashImpl L n e yStar

def signImpl :
    QueryImpl (Bytes →ₒ Bytes) (StateT (Table L × Nat) ProbComp) := fun M => do
  let salt ← ($ᵗ Vector UInt8 L : ProbComp _)
  let mHash ← hashImpl L n e yStar M
  let M' := List.replicate 8 (0x00 : UInt8) ++ mHash.toList ++ salt.toList
  let (T, tries) ← get
  match ← (sampleRep n e 1 tries : ProbComp _) with
  | (some (x, y), tries) =>
    let (h, blocks) ← (program L n y salt.toList : ProbComp _)
    set (T ++ [(M', h, none)] ++ mgfEntries blocks, tries)
    pure ((I2OSP(x, modulusLength n)).getD [])
  | (none, tries) =>
    set (T, tries)
    pure []

def embeddedAt {L : Nat} (T : Table L) (y : Nat) : Option Nat :=
  T.findSome? fun
    | (_, _, some (x, y')) => if y' = y then some x else none
    | _ => none

def extract {L : Nat} (n e yStar : Nat) (S : List UInt8) (T : Table L) : Nat :=
  if modulusLength n < S.length then 0 else
  let s := OS2IP(S)
  match embeddedAt T (Nat.powMod s e n) with
  | some x =>
    if Nat.gcd x n = 1 then s * modInv x n % n else invertByFactor n e (Nat.gcd x n) yStar
  | none => 0

def simRun (tries : Nat) (forger : Forger L) :
    ProbComp ((Bytes × Bytes) × Table L × Nat) := do
  let (forgery, s) ← (simulateQ (roImpl L n e yStar + signImpl L n e yStar)
    (forger ⟨n, e⟩)).run ([], tries)
  let (message, signature) := forgery
  let (_, s) ← (pssVerifyWith (hashImpl L n e yStar) n e message signature L).run s
  return (forgery, s)

def tryBudget (k points : Nat) : Nat := 256 * (Nat.sqrt (k * 7 / 10) + Nat.sqrt points + 2) ^ 2

end Reduction

open Reduction

public def pssReduction (L : Nat) (forger : Forger L) (qSign qHash : Nat) (pk : PublicKey)
    (yStar : Nat) : ProbComp Nat :=
  if yStar = 0 then pure 0
  else if Nat.gcd yStar pk.n ≠ 1 then pure (invertByFactor pk.n pk.e (Nat.gcd yStar pk.n) yStar)
  else do
    let ((_, signature), T, _) ←
      simRun L pk.n pk.e yStar (tryBudget (8 * L) (qHash + 2 * qSign + 2)) forger
    return extract pk.n pk.e yStar signature T

end RsaPss
