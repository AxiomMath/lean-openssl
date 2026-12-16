module

public import RsaPss.KeyGeneration
public import VCVio.OracleComp.EvalDist.Measure

@[expose] public section

open OracleComp
open scoped ENNReal

namespace RsaPss

abbrev Inverter := (pk : PublicKey) → (challenge : Nat) → ProbComp Nat

/-- RSA inversion for the signer's key distribution, as in
[Jonsson], Section 9. The inverter sees only the public key and image. -/
noncomputable def rsaAdvantage (G : ProbComp RsaKey) (inv : Inverter) : ℝ≥0∞ :=
  𝒟[do
    let (pk, _) ← keyGen G
    let x ← $[0..pk.n - 1]
    let candidate ← inv pk (Nat.powMod x.val pk.e pk.n)
    return decide (candidate = x.val)] {true}

end RsaPss
