module

public import RsaPss.Signer

@[expose] public section

open OracleSpec

namespace RsaPss.Proofs

abbrev ForgerOracles (L : Nat) := (unifSpec + hashSpec L) + (List UInt8 →ₒ List UInt8)

abbrev Forger (L : Nat) := PublicKey → OracleComp (ForgerOracles L) (List UInt8 × List UInt8)

end RsaPss.Proofs
