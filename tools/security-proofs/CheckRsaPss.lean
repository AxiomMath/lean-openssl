import Lean
import RsaPss

open Lean Meta Elab Command

-- Start at the statement. Follow local definitions, including private ones, and stop at proof bodies.
private def checkStatement (root : Name) : MetaM Unit := do
  let env ← getEnv
  let some pkg := (env.getModuleIdxFor? root).bind env.getModulePackageByIdx?
    | throwError "cannot determine the package of {root}"
  let mut seen : NameSet := {}
  let mut todo := #[(root, root, true)]
  while let some (n, parent, inStatement) := todo.back? do
    todo := todo.pop
    let some idx := env.getModuleIdxFor? n | throwError "unknown module for {n}"
    if env.getModulePackageByIdx? idx != some pkg then continue
    let mod := env.header.moduleNames[idx.toNat]!
    let ci ← getConstInfo n
    let proof ← isProp ci.type
    -- Group operations carry proofs of closure and the group laws.
    let proofModule := mod.getPrefix.components.any fun part => part == `Proofs || part == `Proof
    if proofModule && (inStatement || !proof) then
      throwError "{root}: {parent} depends on {n} from {mod}"
    if seen.contains n then continue
    seen := seen.insert n
    let inType := ci.type.getUsedConstantsAsSet
    let deps := if proof then inType else ci.getUsedConstantsAsSet
    for dep in deps do
      todo := todo.push (dep, n, (n == root || !proof) && inType.contains dep)

run_cmd liftTermElabM do
  checkStatement ``RsaPss.pss_security
