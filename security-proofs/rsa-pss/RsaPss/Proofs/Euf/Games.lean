module

import all RsaPss.Proofs.Reduction
import all RsaPss.Proofs.Scheme
import VCVio.OracleComp.SimSemantics.QueryImpl.Compose
import VCVio.OracleComp.Coercions.SubSpec
import VCVio.OracleComp.Constructions.SampleableType

open OracleSpec OracleComp
open Spec.Modarith

namespace RsaPss.Proofs.Euf

open Reduction

variable {L : ℕ}

structure St (L : ℕ) where
  cache : (hashSpec L).QueryCache
  keys : List (List UInt8)
  log : List (List UInt8 × Vector UInt8 L)
  bad : Bool

def St.init : St L := ⟨∅, [], [], false⟩

def St.put (s : St L) (X : List UInt8) (v : Vector UInt8 L) : St L :=
  match s.cache X with
  | some _ => s
  | none => { s with cache := s.cache.cacheQuery X v, keys := s.keys ++ [X] }

def St.putAll (s : St L) (es : List (List UInt8 × Vector UInt8 L)) : St L :=
  es.foldl (fun s e => s.put e.1 e.2) s

def blockPt (h : Vector UInt8 L) (c : ℕ) : List UInt8 := h.toList ++ (I2OSP(c, 4)).getD []

def blockEntriesFrom (h : Vector UInt8 L) : ℕ → List (Vector UInt8 L) →
    List (List UInt8 × Vector UInt8 L)
  | _, [] => []
  | c, b :: bs => (blockPt h c, b) :: blockEntriesFrom h (c + 1) bs

def blockEntries (h : Vector UInt8 L) (bs : List (Vector UInt8 L)) :
    List (List UInt8 × Vector UInt8 L) :=
  blockEntriesFrom h 0 bs

noncomputable def sampleBlocks (L B : ℕ) : ProbComp (List (Vector UInt8 L)) :=
  (List.range B).mapM fun _ => ($ᵗ Vector UInt8 L : ProbComp _)

def mPrime (mHash salt : Vector UInt8 L) : List UInt8 :=
  List.replicate 8 (0x00 : UInt8) ++ mHash.toList ++ salt.toList

abbrev progSpec (L : ℕ) : OracleSpec (List UInt8) := List UInt8 →ₒ Vector UInt8 L

abbrev logSpec (L : ℕ) : OracleSpec (List UInt8 × Vector UInt8 L) := _ →ₒ Unit

abbrev ExtSpec (L : ℕ) := ((unifSpec + hashSpec L) + progSpec L) + logSpec L

def hashE (X : List UInt8) : OracleComp (ExtSpec L) (Vector UInt8 L) :=
  liftM ((ExtSpec L).query (.inl (.inl (.inr X))))

def progE (M' : List UInt8) : OracleComp (ExtSpec L) (Vector UInt8 L) :=
  liftM ((ExtSpec L).query (.inl (.inr M')))

def logE (M : List UInt8) (mH : Vector UInt8 L) : OracleComp (ExtSpec L) Unit :=
  liftM ((ExtSpec L).query (.inr (M, mH)))

def unifE {α : Type} (p : ProbComp α) : OracleComp (ExtSpec L) α :=
  simulateQ (fun k => liftM ((ExtSpec L).query (.inl (.inl (.inl k))))) p

noncomputable def signLazy (n d : ℕ) (M : List UInt8) : OracleComp (ExtSpec L) (List UInt8) := do
  let salt ← unifE ($ᵗ Vector UInt8 L)
  let mH ← hashE M
  let σ ← pssSignWith hashE ⟨n, d⟩ salt.toList M
  logE M mH
  pure σ

noncomputable def signEager (n d : ℕ) (M : List UInt8) :
    OracleComp (ExtSpec L) (List UInt8) := do
  let salt ← unifE ($ᵗ Vector UInt8 L)
  let mH ← hashE M
  let _ ← progE (mPrime mH salt)
  let σ ← pssSignWith hashE ⟨n, d⟩ salt.toList M
  logE M mH
  pure σ

def unifB : QueryImpl unifSpec (StateT (St L) ProbComp) :=
  fun k => (liftM (unifSpec.query k) : StateT (St L) ProbComp _)

noncomputable def hashLazy : QueryImpl (hashSpec L) (StateT (St L) ProbComp) := fun X => do
  let s ← get
  match s.cache X with
  | some v => pure v
  | none =>
    let v ← ($ᵗ Vector UInt8 L : ProbComp _)
    set (s.put X v)
    pure v

def St.seedHit (s : St L) (h : Vector UInt8 L) : Prop :=
  ∃ X, (s.cache X).isSome ∧ X.length = L + 4 ∧ X.take L = h.toList

open Classical in
noncomputable def hashEager (B : ℕ) : QueryImpl (hashSpec L) (StateT (St L) ProbComp) :=
  fun X => do
  let s ← get
  match s.cache X with
  | some v => pure v
  | none =>
    if isMPrime L X then
      let h ← ($ᵗ Vector UInt8 L : ProbComp _)
      let bs ← (sampleBlocks L B : ProbComp _)
      set { ((s.put X h).putAll (blockEntries h bs)) with bad := s.bad || decide (s.seedHit h) }
      pure h
    else
      let v ← ($ᵗ Vector UInt8 L : ProbComp _)
      set (s.put X v)
      pure v

noncomputable def progLazy : QueryImpl (progSpec L) (StateT (St L) ProbComp) := hashLazy

noncomputable def progEager (B : ℕ) : QueryImpl (progSpec L) (StateT (St L) ProbComp) :=
  fun M' => do
  let s ← get
  match s.cache M' with
  | some v => pure v
  | none =>
    let h ← ($ᵗ Vector UInt8 L : ProbComp _)
    let bs ← (sampleBlocks L B : ProbComp _)
    set ((s.put M' h).putAll (blockEntries h bs))
    pure h

def logB : QueryImpl (logSpec L) (StateT (St L) ProbComp) :=
  fun q => modify fun s => { s with log := s.log ++ [q] }

noncomputable def baseB (H : QueryImpl (hashSpec L) (StateT (St L) ProbComp))
    (P : QueryImpl (progSpec L) (StateT (St L) ProbComp)) :
    QueryImpl (ExtSpec L) (StateT (St L) ProbComp) :=
  ((unifB (L := L) + H) + P) + logB (L := L)

def liftL {α : Type} (oa : OracleComp (unifSpec + hashSpec L) α) : OracleComp (ForgerOracles L) α :=
  simulateQ (fun t => liftM ((ForgerOracles L).query (.inl t))) oa

abbrev Out (L : ℕ) := List UInt8 × List UInt8 × Bool × Vector UInt8 L

noncomputable def gameO {G : ProbComp RsaKey} (adv : SignatureAlg.UnforgeableAdversary (scheme L G))
    (pk : PublicKey) : OracleComp (ForgerOracles L) (Out L) := do
  let MS ← adv.main pk
  let v ← liftL ((scheme L G).verify pk MS.1 MS.2)
  let hM ← liftL (hashQuery MS.1)
  pure (MS.1, MS.2, v, hM)

noncomputable def outerB (H : QueryImpl (hashSpec L) (StateT (St L) ProbComp))
    (P : QueryImpl (progSpec L) (StateT (St L) ProbComp))
    (sign : List UInt8 → OracleComp (ExtSpec L) (List UInt8)) :
    QueryImpl (ForgerOracles L) (StateT (St L) ProbComp) := fun
  | .inl t => baseB H P (.inl (.inl t))
  | .inr M => simulateQ (baseB H P) (sign M)

def Win (z : Out L × St L) : Prop := z.1.2.2.1 = true ∧ z.1.1 ∉ z.2.log.map Prod.fst

def Coll (z : Out L × St L) : Prop := ∃ q ∈ z.2.log, q.1 ≠ z.1.1 ∧ q.2 = z.1.2.2.2

noncomputable def game {G : ProbComp RsaKey} (O : QueryImpl (ForgerOracles L) (StateT (St L) ProbComp))
    (adv : SignatureAlg.UnforgeableAdversary (scheme L G)) (pk : PublicKey) :
    ProbComp (Out L × St L) :=
  (simulateQ O (gameO adv pk)).run St.init

end RsaPss.Proofs.Euf
