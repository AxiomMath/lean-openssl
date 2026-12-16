module

public import RsaPss.Assumption
public import RsaPss.Signer
public import Machine
public import VCVio.CryptoFoundations.SignatureAlg
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import RsaPss.Proofs.Security

@[expose] public section

open OracleSpec OracleComp Spec.Notation Spec.Modarith
open scoped ENNReal

namespace RsaPss

abbrev Message := List UInt8
abbrev Signature := List UInt8

/-- The oracles the forger has access to: oracle 0 samples, 1 hashes and 2 signs. -/
abbrev ForgerOracles (L : Nat) := (unifSpec + hashSpec L) + (Message →ₒ Signature)

/-- A forger gets a public key, can sample, hash and request signatures, and returns a message
and a signature. -/
abbrev Forger (L : Nat) := PublicKey → OracleComp (ForgerOracles L) (Message × Signature)

/-- Convert the forger into an adversary. -/
def Forger.toMachineAdversary {L : Nat} (forger : Forger L) :
    Machine.Adversary := fun pk => do
  let hash : QueryImpl (hashSpec L) (OracleComp Machine.Oracles) := fun x => do
    let a ← Machine.bytesOracle 1 x
    return Vector.ofFn fun i => a.getD i 0
  let (msg, sig) ← simulateQ ((Machine.coins + hash) + Machine.bytesOracle 2)
    (forger ⟨(pk.getD 0 (.num 0)).toNat, (pk.getD 1 (.num 0)).toNat⟩)
  return [.bytes msg, .bytes sig]

/-- The inputs of the machine: a public key and an RSA image. -/
def PublicKey.toVals (pk : PublicKey) (y : Nat) : List Machine.Val := [.num pk.n, .num pk.e, .num y]

/-- The verifier: Given a public key, message and signature, outputs whether the signature is valid. -/
abbrev Verifier (L : Nat) := PublicKey → Message → Signature → OracleComp (unifSpec + hashSpec L) Bool

/-- The scheme we prove secure. It uses the given key generator and verifier, and hard-codes
    `pssSign` as the signing algorithm. -/
def scheme (L : Nat) (G : ProbComp RsaKey) (verify : Verifier L) :
    SignatureAlg (OracleComp (unifSpec + hashSpec L)) Message PublicKey SecretKey Signature where
  keygen := liftM (keyGen G)
  sign _ := pssSign
  verify := verify

/-- Forward sampling and answer each hash query using the supplied function. -/
abbrev fixedHashOracle (Hash : Spec.HashFunction) :=
  unifFwdAnswerImpl (spec := hashSpec Hash.L) Hash.hash

/-- Repeated hash queries get the same answer. Each new input gets a uniform digest. -/
noncomputable def runtime (L : Nat) : ProbCompRuntime (OracleComp (unifSpec + hashSpec L)) :=
  ProbCompRuntime.rom (hashSpec L)

/-- At most `qSign` signing queries and `qHash` hash queries by a chosen-message forger. -/
def queryBound {L : Nat} {α : Type}
    (run : OracleComp (ForgerOracles L) α) (qSign qHash : Nat) : Prop :=
  run.IsQueryBoundP (·.isRight) qSign ∧
    run.IsQueryBoundP (fun query => query.elim Sum.isRight (fun _ => false)) qHash

-- Citations such as [Jonsson] and [RFC 8017] refer to the references in `README.md`.

/-- RSA-PSS in the random-oracle model for every distribution of two-prime [RFC 8017] keys.
[Jonsson] inspired the reduction. We prove EUF-CMA. -/
theorem pss_security :
  ∃ verify : (L : Nat) → Verifier L,

    -- With the hash fixed, verification agrees with the spec's `pssVerify` on every input.
    (∀ (Hash : Spec.HashFunction) (pk : PublicKey) msg sig,
      simulateQ (fixedHashOracle Hash) (verify Hash.L pk msg sig) =
        pure (Spec.RsaVerify.pssVerify Hash pk.n pk.e msg sig Hash.L)) ∧

    -- Honest signatures verify when OpenSSL accepts the keys and the encoding fits.
    (∀ (G : ProbComp RsaKey) (L : ℕ+),
      (∀ key ∈ support G, Spec.RsaVerify.publicKeyOk key.n key.e = true ∧
        2 * L + 2 ≤ ⌈(bits key.n - 1) / 8⌉) →
      (scheme L G (verify L)).PerfectlyComplete (runtime L)) ∧

    -- The scheme is unforgeable (EUF-CMA): there exists an efficient reduction such that
    -- any efficient signature forger can be turned into an efficient RSA inverter.
    ∃ reduction : (L qSign qHash : Nat) → Machine.Prog,

      -- For all key generators with keys of at most k bits and all hash lengths L...
      ∀ (G : ProbComp RsaKey) (L : ℕ+),
      ∀ (k : Nat), (∀ key ∈ support G, bits key.n ≤ k) →
        let S := scheme L G (verify L)

        -- ... and any adversary doing at most qSign and qHash signing
        --     and hashing queries...
        ∀ (adv : SignatureAlg.UnforgeableAdversary S) (qSign qHash : Nat),
          (∀ pk, queryBound (adv.main pk) qSign qHash) →

          let prog := reduction L qSign qHash

          -- ... the probability of the adversary forging a signature is bounded
          --     by the probability of the reduction breaking the RSA assumption,
          --     plus a small term, which is quadratic in the number of forger queries.
          let maskBlocks := ⌈(⌈(k - 1) / 8⌉ - L - 1) / L⌉
          let qReal := qHash + qSign * (maskBlocks + 2) + (maskBlocks + 3)
          let qProg := qHash + 2 * qSign
          let loss := qReal.choose 2 + (qHash + qSign + 2) * (qProg + maskBlocks + 2) +
            2 * qSign * qProg + 1

          SignatureAlg.unforgeableAdvantage (runtime L) adv ≤
            rsaAdvantage G (fun pk y =>
              (·.1.toNat) <$> Machine.run prog (Forger.toMachineAdversary adv.main) (pk.toVals y)) +
              (loss : ℝ≥0∞) / 2^(8 * (L : Nat)) ∧

          -- The inverter runs the forger once and pays for the octets the forger writes. As
          -- in [Jonsson], Theorem 9.1, it makes about 2^8 · (qHash + 2 · qSign + 8 · L) tries,
          -- and each try costs one `c · x^e mod n`, at most `Tf`. `w` bounds the octets of its
          -- own numbers.
          let Q := qHash + qSign
          let w := ⌈k / 8⌉ + L + ⌈bits (Q + L) / 8⌉ + 12
          prog.size ≤ 3500 + 2 * ⌈bits (Q + L) / 8⌉ ∧
          (∀ key ∈ support G, ∀ y < key.n,
            let Tf := 6 * (bits key.e + 3) * (w + 1)^2
            ∀ out ∈ support (Machine.run prog (Forger.toMachineAdversary adv.main)
                (key.publicKey.toVals y)),
              out.2.calls ≤ 1 ∧
              out.2.cost ≤ 2^10 * (qProg + 8 * L + 8) * Tf + 2^12 * w^3 + 2^6 * out.2.io) ∧

          -- Example: Concrete probabilities & cost for 2048-bit public keys, 256-bit hashes and
          -- public exponents below 2^17, such as 65537.
          (k = 2048 → L = 32 → Q < 2^128 →
            SignatureAlg.unforgeableAdvantage (runtime L) adv ≤
              rsaAdvantage G (fun pk y =>
                (·.1.toNat) <$> Machine.run prog (Forger.toMachineAdversary adv.main)
                  (pk.toVals y)) +
                ((Q + 1)^2 : Nat) / 2^250 ∧

            prog.size ≤ 3510 ∧
            ∀ key ∈ support G, key.e < 2^17 → ∀ y < key.n,
              ∀ out ∈ support (Machine.run prog (Forger.toMachineAdversary adv.main)
                  (key.publicKey.toVals y)),
                out.2.calls ≤ 1 ∧
                out.2.cost ≤ 2^32 * (Q + 2^9) + 2^6 * out.2.io) :=
  Proofs.security

end RsaPss
