module

import all RsaPss.Proofs.Scheme
import all RsaPss.Proofs.Natural
import all RsaPss.Proofs.IdSpec
import all RsaVerify

open OracleSpec OracleComp

namespace RsaPss.Proofs.Refine

theorem simulateQ_hashQuery {L : Nat} (impl : QueryImpl (unifSpec + hashSpec L) ProbComp)
    (x : List UInt8) : simulateQ impl (hashQuery x) = impl (.inr x) := by
  simp [hashQuery]

theorem simulateQ_pssVerifyWith (Hash : Spec.HashFunction)
    (impl : QueryImpl (unifSpec + hashSpec Hash.L) ProbComp)
    (himpl : ∀ x, impl (.inr x) = pure (Hash.hash x)) (n e : Nat) (M S : List UInt8)
    (sLen : Nat) :
    simulateQ impl (pssVerifyWith hashQuery n e M S sLen) =
      pure (Spec.RsaVerify.pssVerify Hash n e M S sLen) := by
  rw [Proofs.pssVerifyWith_natural (fun mx => simulateQ impl mx) (fun a => simulateQ_pure impl a)
    (fun mx my => simulateQ_bind impl mx my)]
  simp only [simulateQ_hashQuery, himpl]
  rw [← Proofs.pssVerifyWith_natural (m := Id) (n := ProbComp) (fun x => pure x) (fun _ => rfl)
    (fun x f => by simp; rfl) Hash.hash n e M S sLen,
    Proofs.pssVerifyWith_id Hash.L_pos Hash.hash]
  congr 1

end RsaPss.Proofs.Refine
