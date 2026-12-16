module

public import Drbg
public import Partial
public import PublicKey
public import tls.Config
import all Drbg

/-!
# The TLS client's random bytes

The host seeds the primary DRBG, which seeds the public and private DRBGs. Setup draws from
both. During the handshake the private DRBG supplies key shares and the public DRBG supplies
the client random and session ID.

Sources: All three use AES-256 CTR_DRBG with the derivation function
([NIST SP 800-90A Rev. 1, §§9–10](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=34)).
-/

namespace Spec.TlsConn

/-- AES-256 (`Nk = 8`), with the derivation function, and a counter of the whole block. -/
public def alg : Spec.Drbg.CtrAlg := ⟨8, by decide, true, 16, by decide⟩

/-- The AES-256 CTR_DRBG mechanism used by every generator. -/
public def mechanism : Spec.Drbg.Mechanism (Spec.Drbg.CtrDrbg.State alg) := Spec.Drbg.ctrDrbg alg

-- Unspecified in SP 800-90A §8.7.1; OpenSSL's choice: "OpenSSL NIST SP 800-90A DRBG" and a zero
-- byte, for every DRBG.
def personalization : List UInt8 :=
  "OpenSSL NIST SP 800-90A DRBG".toUTF8.toList ++ [0]

/-- An instantiated DRBG, with the time of its last (re)seeding, the number of (re)seedings plus
one, and the primary's `count` at its last seed. -/
public structure Drbg where
  /-- The CTR_DRBG state. -/
  drbg : Spec.Drbg.Drbg (Spec.Drbg.CtrDrbg.State alg)
  /-- Time of the last seed, in seconds. -/
  time : Nat
  /-- Generation of the last seed. -/
  count : Nat
  /-- Generation of the primary at the last seed. -/
  parentCount : Nat
  deriving @[expose] DecidableEq

/-- The DRBGs that exist. -/
public structure Rng where
  /-- The generator seeded by the host. -/
  primary : Option Drbg
  /-- The generator for public values. -/
  pub : Option Drbg
  /-- The generator for private values. -/
  priv : Option Drbg
  deriving @[expose] DecidableEq

/-- No DRBG yet. -/
public def Rng.empty : Rng := ⟨none, none, none⟩

-- Unspecified in SP 800-90A §8.6.8; OpenSSL's choice: the primary reseeds after 2^8 requests or
-- one hour, the other two after 2^16 requests or seven minutes, and a DRBG also reseeds when the
-- clock went back.
def primaryInterval : Nat := 2 ^ 8
def primaryTimeInterval : Nat := 60 * 60
def secondaryInterval : Nat := 2 ^ 16
def secondaryTimeInterval : Nat := 7 * 60

/-- The DRBG has served its requests, or its time, or the clock went back. -/
def due (d : Drbg) (interval timeInterval now : Nat) : Bool :=
  interval ≤ d.drbg.reseedCounter || now < d.time || timeInterval ≤ now - d.time

/-- The count after a (re)seeding: one more, from `1` again after `2^32 - 1`. -/
def nextCount (c : Nat) : Nat := if c + 1 = 2 ^ 32 then 1 else c + 1

/-- `n` bytes of the host's random stream, with the primary's address XORed into the first
four. -/
-- Unspecified in SP 800-90A §8.6.5; OpenSSL's choice of the additional XOR.
def seedSource (primaryDrbgAddress : Vector UInt8 4) (n : Nat) : HostComp (List UInt8) :=
  return (← HostComp.randomBytes n).mapIdx fun i b => b ^^^ primaryDrbgAddress.toList.getD i 0

/-- One request to the primary; when it reseeds, the reseed takes `adin` and the generate gets
none. -/
def primaryRequest (primaryDrbgAddress : Vector UInt8 4) (now : Nat) (rng : Rng) (n : Nat)
    (adin : List UInt8) : OptionT HostComp (List UInt8 × Rng) := do
  let some d := rng.primary | failure
  let (d, adin) ← if due d primaryInterval primaryTimeInterval now then do
      let e ← seedSource primaryDrbgAddress 32
      let some drbg := Spec.Drbg.reseed mechanism d.drbg e adin | failure
      pure ({ d with drbg, time := now, count := nextCount d.count }, [])
    else pure (d, adin)
  let some (out, drbg) := Spec.Drbg.generate mechanism d.drbg n adin | failure
  pure (out, { rng with primary := some { d with drbg } })

/-- The public (`priv = false`) or the private DRBG. -/
def Rng.secondary (rng : Rng) (priv : Bool) : Option Drbg := if priv then rng.priv else rng.pub

def Rng.setSecondary (rng : Rng) (priv : Bool) (d : Drbg) : Rng :=
  if priv then { rng with priv := some d } else { rng with pub := some d }

/-- One request to the public or the private DRBG; it also reseeds after the primary reseeded. -/
def secondaryRequest (primaryDrbgAddress : Vector UInt8 4) (now : Nat) (rng : Rng) (priv : Bool)
    (n : Nat) : OptionT HostComp (List UInt8 × Rng) := do
  let some d := rng.secondary priv | failure
  let some p := rng.primary | failure
  let (d, rng) ← if due d secondaryInterval secondaryTimeInterval now || p.count != d.parentCount
    then do
      let (e, rng) ← primaryRequest primaryDrbgAddress now rng 32 primaryDrbgAddress.toList
      let some drbg := Spec.Drbg.reseed mechanism d.drbg e [] | failure
      let some p := rng.primary | failure
      pure ({ d with drbg, time := now, count := nextCount d.count, parentCount := p.count }, rng)
    else pure (d, rng)
  let some (out, drbg) := Spec.Drbg.generate mechanism d.drbg n [] | failure
  pure (out, rng.setSecondary priv { d with drbg })

/-- The primary, made if there is none; its 48 bytes are the entropy input and the nonce in one
(§8.6.7). -/
def instantiatePrimary (primaryDrbgAddress : Vector UInt8 4) (now : Nat) (rng : Rng) :
    OptionT HostComp Rng :=
  match rng.primary with
  | some _ => pure rng
  | none => do
    let e ← seedSource primaryDrbgAddress 48
    let some drbg := Spec.Drbg.instantiate mechanism e [] personalization | failure
    pure { rng with primary := some ⟨drbg, now, nextCount 1, 0⟩ }

/-- The public or the private DRBG, made if there is none. -/
def instantiateSecondary (primaryDrbgAddress : Vector UInt8 4) (now : Nat) (rng : Rng)
    (priv : Bool) : OptionT HostComp Rng :=
  match rng.secondary priv with
  | some _ => pure rng
  | none => do
    let rng ← instantiatePrimary primaryDrbgAddress now rng
    let (e, rng) ← primaryRequest primaryDrbgAddress now rng 48 primaryDrbgAddress.toList
    let some drbg := Spec.Drbg.instantiate mechanism e [] personalization | failure
    pure (rng.setSecondary priv ⟨drbg, now, nextCount 1, 0⟩)

/-- `n` random bytes at `now` (in seconds), in requests of at most `2^16` bytes, which SP 800-90A
does not refuse. -/
public def bytes (primaryDrbgAddress : Vector UInt8 4) (now : Nat) (rng : Rng) (priv : Bool)
    (n : Nat) : OptionT HostComp (List UInt8 × Rng) := do
  let rng ← instantiateSecondary primaryDrbgAddress now rng priv
  let chunks := List.replicate (n / 2 ^ 16) (2 ^ 16) ++ if n % 2 ^ 16 = 0 then [] else [n % 2 ^ 16]
  chunks.foldlM (fun (out, rng) k => do
    let (more, rng) ← secondaryRequest primaryDrbgAddress now rng priv k
    pure (out ++ more, rng)) ([], rng)

/-! ## Connection draws -/

/-- Host inputs fixed for the duration of one library call. -/
public structure Env where
  /-- The address of the primary DRBG. -/
  primaryDrbgAddress : Vector UInt8 4
  /-- The time of the call, in seconds since 1970. -/
  now : Nat

/-- Which child DRBG supplies a draw. -/
public inductive RandomSource where
  /-- The DRBG for public values such as the ClientHello random. -/
  | publicDrbg
  /-- The DRBG for secret values such as private key shares. -/
  | privateDrbg
  deriving @[expose] DecidableEq

/-- Draw bytes and return the updated DRBGs on success. -/
public def Rng.draw (env : Env) (rng : Rng) (source : RandomSource) (n : Nat) :
    OptionT HostComp (List UInt8 × Rng) :=
  bytes env.primaryDrbgAddress env.now rng (source == .privateDrbg) n

/-- Decode the explicit binary-curve base point twice, then the public point on success. -/
-- Unspecified in RFC 5280; OpenSSL's choice of random draws when loading a trust anchor.
public def anchorDecodes {M : Type → Type} [Monad M] (draw : Nat → M (Option (List UInt8)))
    (loops : {α : Type} → M α) (der : List UInt8) : M Unit := do
  let spki := (Spec.X509.decode der).map (·.tbsCertificate.subjectPublicKeyInfo)
  let keyDraws : M Unit := match spki.bind Spec.Keys.binaryKey? with
    | some (c, bs) => do let _ ← Spec.EcBinary.decodeDraws draw loops c bs
    | none => pure ()
  match spki.bind Spec.Keys.binaryBase? with
  | some (c, base) =>
    let _ ← Spec.EcBinary.decodeDraws draw loops c base
    if ← Spec.EcBinary.decodeDraws draw loops c base then keyDraws
  | none => keyDraws

def drawForSetup (env : Env) (source : RandomSource) (n : Nat) :
    StateT Rng PartialComp (Option (List UInt8)) := fun rng => do
  match ← (rng.draw env source n).run with
  | some (out, next) => return (some out, next)
  | none => return (none, rng)

/-- Initialize the DRBGs and perform the draws for decoding each trust anchor. -/
-- Unspecified in RFC 9846 §4.7.1 and §4.3.2; OpenSSL's choice: setup draws ticket and cookie keys.
public def Rng.setup (env : Env) (cfg : Config) : PartialComp Rng := do
  let setup : StateT Rng PartialComp Unit := do
    discard (drawForSetup env .publicDrbg 16)
    for _ in [:3] do discard (drawForSetup env .privateDrbg 32)
    for der in cfg.anchors do
      anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der
  return (← setup.run Rng.empty).2

end Spec.TlsConn
