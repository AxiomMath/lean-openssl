module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import VCVio.OracleComp.ProbComp.Basic

@[expose] public section

open OracleComp

namespace RsaPss

structure PublicKey where
  n : Nat
  e : Nat

structure SecretKey where
  n : Nat
  d : Nat

/-- An RSA key as in [RFC 8017], Section 3.1, restricted to two primes as in [Jonsson],
Section 4.1. -/
structure RsaKey where
  p : Nat
  q : Nat
  e : Nat
  primeP : p.Prime ∧ Odd p
  primeQ : q.Prime ∧ Odd q
  distinct : p ≠ q
  range : 3 ≤ e ∧ e < p * q
  coprime : e.Coprime (Nat.lcm (p - 1) (q - 1))

def RsaKey.n (key : RsaKey) : Nat := key.p * key.q

/-- `e * d ≡ 1 (mod lcm(p - 1, q - 1))`, as in [RFC 8017], Section 3.2. -/
def RsaKey.d (key : RsaKey) : Nat :=
  ((key.e : ZMod (Nat.lcm (key.p - 1) (key.q - 1)))⁻¹).val

def RsaKey.publicKey (key : RsaKey) : PublicKey := ⟨key.n, key.e⟩
def RsaKey.secretKey (key : RsaKey) : SecretKey := ⟨key.n, key.d⟩

/-- Draw the two prime factors and public exponent jointly from the signer's distribution. -/
def keyGen (G : ProbComp RsaKey) : ProbComp (PublicKey × SecretKey) := do
  let key ← G
  return (key.publicKey, key.secretKey)

end RsaPss
