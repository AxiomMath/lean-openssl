module

import Lean.Util.CollectAxioms
import RsaPss

assert_not_exists RsaPss.Proofs.scheme RsaPss.Proofs.Inverter.prog
assert_not_exists RsaPss.Reduction.simRun RsaPss.Reduction.Table RsaPss.pssVerifyWith

run_cmd do
  let axioms ← Lean.collectAxioms ``RsaPss.pss_security
  unless axioms.toList.Perm [``propext, ``Classical.choice, ``Quot.sound] do
    throwError "unexpected axioms for RsaPss.pss_security: {axioms}"
