module

import RsaPss.Assumption
import RsaPss.Signer
import VCVio.CryptoFoundations.SignatureAlg
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import all RsaPss.Proofs.Reduction

open OracleSpec OracleComp

namespace RsaPss.Proofs

def scheme (L : Nat) (G : ProbComp RsaKey) :
    SignatureAlg (OracleComp (unifSpec + hashSpec L)) (List UInt8) PublicKey SecretKey (List UInt8) where
  keygen := liftM (keyGen G)
  sign _ := pssSign
  verify := fun pk M S => pssVerifyWith hashQuery pk.n pk.e M S L

end RsaPss.Proofs
