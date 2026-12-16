module

public import RsaPss.KeyGeneration
public import RsaVerify
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.SimSemantics.Append.Core

/-! # RSASSA-PSS signing ([RFC 8017])

[TLS 1.3 §4.3.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.3.3) uses the same hash
for PSS and MGF1 and sets the salt length to the digest length. Write `++` for octet-string concatenation. -/

@[expose] public section

open OracleSpec OracleComp Spec.Notation Spec.Modarith

namespace RsaPss

abbrev hashSpec (L : Nat) : OracleSpec (List UInt8) := List UInt8 →ₒ Vector UInt8 L

variable {m : Type → Type} [Monad m] {hLen : Nat}

/-- MGF1, [RFC 8017], Appendix B.2.1. -/
def mgf1With (hash : List UInt8 → m (Vector UInt8 hLen)) (mgfSeed : List UInt8) (maskLen : Nat) :
    OptionT m (List UInt8) :=
  if 2 ^ 32 * hLen < maskLen then failure  -- 1. Mask too long
  else do
    -- 2–3. Concatenate the digest blocks in counter order.
    let T ← (List.range ⌈maskLen / hLen⌉).mapM fun counter => do
      let C ← OptionT.mk (pure I2OSP(counter, 4))
      let H ← (OptionT.lift (hash (mgfSeed ++ C)) : OptionT m (Vector UInt8 hLen))
      pure H.toList
    pure (T.flatten.take maskLen)  -- 4

def clearLeftmostBits (n : Nat) : List UInt8 → List UInt8
  | [] => []
  | b :: rest => UInt8.ofNat (b.toNat % 2 ^ (8 - n)) :: rest

/-- EMSA-PSS-ENCODE, [RFC 8017], Section 9.1.1. -/
def emsaPssEncodeWith (hash : List UInt8 → m (Vector UInt8 hLen)) (salt M : List UInt8)
    (emBits : Nat) : m (Option (List UInt8)) := do
  let emLen := ⌈emBits / 8⌉
  let sLen := salt.length
  -- 1. The hash oracle accepts every message length.
  let mHash := (← hash M).toList                                     -- 2
  if emLen < hLen + sLen + 2 then return none                        -- 3
  -- 4. The signer supplies a fresh uniform salt.
  let M' := (List.replicate 8 (0x00 : UInt8) ++ mHash) ++ salt       -- 5
  let H := (← hash M').toList                                        -- 6
  let PS := List.replicate (emLen - sLen - hLen - 2) (0x00 : UInt8)  -- 7
  let DB := (PS ++ [0x01]) ++ salt                                   -- 8
  match ← (mgf1With hash H (emLen - hLen - 1)).run with              -- 9
  | none => return none
  | some dbMask =>
    let maskedDB := List.zipWith (· ^^^ ·) DB dbMask                 -- 10
    let maskedDB := clearLeftmostBits (8 * emLen - emBits) maskedDB  -- 11
    let EM := (maskedDB ++ H) ++ [0xbc]                              -- 12
    return some EM                                                   -- 13

/-- RSASSA-PSS-SIGN, [RFC 8017], Section 8.1.1.
The byte-string interface represents an encoding error by the empty string. -/
def pssSignWith (hash : List UInt8 → m (Vector UInt8 hLen)) (sk : SecretKey) (salt M : List UInt8) :
    m (List UInt8) := do
  let modBits := bits sk.n
  let k := ⌈modBits / 8⌉
  match ← emsaPssEncodeWith hash salt M (modBits - 1) with           -- 1
  | none => return []
  | some EM =>
    let m := OS2IP(EM)                                               -- 2a
    -- 2b. RSASP1 (§5.2.1). The encoding has at most modBits − 1 bits, so m < n.
    let s := Nat.powMod m sk.d sk.n
    let S := (I2OSP(s, k)).getD []                                   -- 2c
    return S                                                         -- 3

def hashQuery {L : Nat} (x : List UInt8) : OracleComp (unifSpec + hashSpec L) (Vector UInt8 L) :=
  liftM ((unifSpec + hashSpec L).query (.inr x))

def pssSign {L : Nat} (sk : SecretKey) (M : List UInt8) :
    OracleComp (unifSpec + hashSpec L) (List UInt8) := do
  let salt ← ($ᵗ Vector UInt8 L : ProbComp (Vector UInt8 L))  -- §9.1.1, step 4
  pssSignWith hashQuery sk salt.toList M

end RsaPss
