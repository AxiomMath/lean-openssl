import Lean

/-!
# The audit checks

The spec is the modules of `spec_framework` and of the Lake packages that `#spec_packages` names;
the theory packages are those that `#theory_packages` names (in openssl-spec, `theory/`). The
reader also reviews the packages that `#trusted_packages` names.

`#assert_spec_module M` checks that `M` is a module of the spec, and that it and every module of
the spec that it imports:

- import only `Init`, the spec and the theory packages,
- use a theory package in a definition only in a proposition or a proof, except in `…Theorems`,
- declare no `axiom`, `opaque`, `unsafe`, `@[implemented_by]` or `@[extern]` constant,
- state theorems that mention only `Init`, these modules and the theory packages,
- rest only on `propext`, `Classical.choice`, `Quot.sound` (theorems, theory-using definitions).

`#assert_implementation c : T` checks that:

- `c` has the type `T`, which mentions only `Init`, modules checked in this file and modules of
  the packages that `#trusted_packages` names, and constants that are closed data: definitions
  whose type and value mention only `Init` and proofs about it (such as an address
  `#v[208, 204, 18, 0]` given a name),
- `c` rests only on `propext`, `Classical.choice` and `Quot.sound`,
- no constant whose code `c` runs, outside `Init`, `Std` and `Lean`, has `@[implemented_by]`,
  `@[extern]` or `@[init]`. So the code that runs is the code that the proofs are about.

A proof cannot change what a definition computes, so the theory packages need no audit.
No command sees an `example`, so the spec builds with `warningAsError`: a test vector proved
with `sorry` then fails the build.
-/

open Lean Elab Command

namespace Spec.Audit

/-- The package of the imported module `m`, as Lake built it. -/
def packageOf? (env : Environment) (m : Name) : Option String :=
  (env.getModuleIdx? m).bind env.getModulePackageByIdx?

/-- The Lake packages of the spec, besides `spec_framework`, the theory packages and the trusted
packages, as `#spec_packages`, `#theory_packages` and `#trusted_packages` name them in this
file. -/
structure Packages where
  /-- The spec's packages (`#spec_packages`). -/
  spec : Array String := #[]
  /-- The theory packages (`#theory_packages`). -/
  theory : Array String := #[]
  /-- The trusted packages (`#trusted_packages`). -/
  trusted : Array String := #[]
  deriving Inhabited

initialize packagesExt : EnvExtension Packages ←
  registerEnvExtension (pure {}) (asyncMode := .sync)

/-- `m` is a module of the spec: of `spec_framework`, or of a package that `#spec_packages`
names. -/
def isSpecModule (env : Environment) (m : Name) : Bool :=
  (packageOf? env m).any fun p =>
    p == "spec_framework" || (packagesExt.getState env).spec.contains p

/-- `m` is a module of a theory package, which `#theory_packages` names. -/
def isTheoryModule (env : Environment) (m : Name) : Bool :=
  (packageOf? env m).any ((packagesExt.getState env).theory.contains ·)

/-- `m` is a module of a package that `#trusted_packages` names. -/
def isTrustedModule (env : Environment) (m : Name) : Bool :=
  (packageOf? env m).any ((packagesExt.getState env).trusted.contains ·)

/-- `#spec_packages p…`: the Lake packages `p…` hold the spec, with `spec_framework`. -/
syntax (name := specPackages) "#spec_packages" (ppSpace ident)+ : command

/-- `#theory_packages p…`: the Lake packages `p…` hold mathematics that a spec may use only in
propositions and proofs. -/
syntax (name := theoryPackages) "#theory_packages" (ppSpace ident)+ : command

/-- `#trusted_packages p…`: the reader reads or trusts the Lake packages `p…`, so the type of an
implementation may mention them. -/
syntax (name := trustedPackages) "#trusted_packages" (ppSpace ident)+ : command

@[command_elab trustedPackages] def elabTrustedPackages : CommandElab
  | `(#trusted_packages $ps:ident*) => modifyEnv fun env => packagesExt.modifyState env fun s =>
      { s with trusted := s.trusted ++ ps.map (·.getId.toString (escape := false)) }
  | _ => throwUnsupportedSyntax

@[command_elab specPackages] def elabSpecPackages : CommandElab
  | `(#spec_packages $ps:ident*) => modifyEnv fun env => packagesExt.modifyState env fun s =>
      { s with spec := s.spec ++ ps.map (·.getId.toString) }
  | _ => throwUnsupportedSyntax

@[command_elab theoryPackages] def elabTheoryPackages : CommandElab
  | `(#theory_packages $ps:ident*) => modifyEnv fun env => packagesExt.modifyState env fun s =>
      { s with theory := s.theory ++ ps.map (·.getId.toString) }
  | _ => throwUnsupportedSyntax

/-- The module that declares `c`, if it is imported. -/
def moduleOf? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind (env.header.moduleNames[·]?)

/-- The constants in `e` that `keep` selects, outside the propositions and proofs in `e`. -/
partial def constantsOutsideProofs (keep : Name → Bool) (e : Expr) : MetaM NameSet := do
  let rec go (e : Expr) : StateT NameSet MetaM Unit := do
    let propOrProof ← try (pure ((← Meta.isProp e) || (← Meta.isProof e))) catch _ => pure false
    if propOrProof then return
    match e with
    | .const c _ => if keep c then modify (·.insert c)
    | .app f a => go f; go a
    | .lam n t b bi | .forallE n t b bi =>
      go t
      Meta.withLocalDecl n bi t fun x => go (b.instantiate1 x)
    | .letE n t v b _ =>
      go t; go v
      Meta.withLetDecl n t v fun x => go (b.instantiate1 x)
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => pure ()
  let ((), s) ← (go e).run {}
  return s

/-- `m` is a theorems file (`<Name>Theorems`), which a reader need not read. -/
def isTheoremsModule (m : Name) : Bool := m.toString.endsWith "Theorems"

/-- The constants of `ci` from a theory package or a theorems file. -/
def theoryOrTheoremsConstants (env : Environment) (ci : ConstantInfo) : Array Name :=
  (ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]).filter fun c =>
    (moduleOf? env c).any fun m => isTheoryModule env m || isTheoremsModule m

/-- `c` is from a theory package, or is a definition of a theorems file that uses one, directly or
not, outside its propositions and proofs. -/
partial def builtOnTheory (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some m := moduleOf? env c | return false
  if isTheoryModule env m then return true
  unless isTheoremsModule m do return false
  let some ci := env.find? c | return false
  if ci matches .thmInfo _ then return false
  let cands := theoryOrTheoremsConstants env ci
  if cands.isEmpty then return false
  let keep := (cands.contains ·)
  let t ← constantsOutsideProofs keep ci.type
  let v ← match ci.value? with
    | some v => constantsOutsideProofs keep v
    | none => pure {}
  (t.toList ++ v.toList).anyM builtOnTheory

def moduleData? (env : Environment) (m : Name) : Option ModuleData := do
  let i ← env.header.moduleNames.idxOf? m
  env.header.moduleData[i]?

/-- Every module `m` imports, directly or not. -/
def importClosure (env : Environment) (m : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : List Name := [m]
  -- Each module enters `todo` at most once per importer, so this many rounds
  -- always suffice.
  for _ in [0:env.header.moduleNames.size * env.header.moduleNames.size + 1] do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      for imp in (moduleData? env x).map (·.imports) |>.getD #[] do
        unless seen.contains imp.module do
          seen := seen.insert imp.module
          todo := imp.module :: todo
  return seen

/-- The suffixes of the theorems Lean generates for a definition, a structure
or an inductive type. -/
def generatedSuffixes : List String :=
  ["injEq", "inj", "sizeOf_spec", "eq_def", "eq_unfold", "ext_iff", "ext", "ofNat_ctorIdx"]

/-- A theorem that Lean generated, not one that the file states. -/
def isGeneratedTheorem (env : Environment) (mod : Name) (n : Name) : Bool :=
  n.isInternalDetail ||
  match n with
  | .str p s =>
    let fromSameModule := (env.getModuleIdxFor? p).bind (env.header.moduleNames[·]?) == some mod
    let parentNotTheorem := match env.find? p with
      | some (.thmInfo _) => false
      | some _ => true
      | none => false
    fromSameModule && parentNotTheorem &&
      (generatedSuffixes.contains s || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit))
  | _ => false

/-- What makes the code of `n` other than its definition, if anything. -/
def codeProblem (env : Environment) (n : Name) : Option String :=
  if (Compiler.getImplementedBy? env n).isSome then some s!"{n} has @[implemented_by]"
  else if isExtern env n then some s!"{n} has @[extern]"
  else if (getInitFnNameFor? env n).isSome then some s!"{n} has @[init]"
  else none

/-- What is wrong with a constant of a spec module, if anything. -/
def specProblem (env : Environment) (ci : ConstantInfo) : Option String :=
  let n := ci.name
  if ci.isUnsafe then some s!"{n} is unsafe"
  else codeProblem env n <|> match ci with
    | .axiomInfo _ => some s!"{n} is an axiom"
    | .opaqueInfo _ => some s!"{n} is opaque (a `partial def` or `opaque`)"
    | .quotInfo _ => some s!"{n} is a quotient primitive"
    | _ => none

/-- `m` is a module of Lean itself, whose code the build trusts. -/
def isLeanModule (m : Name) : Bool := [`Init, `Std, `Lean].any (·.isPrefixOf m)

/-- The code problems of the constants whose code `c` runs, outside Lean's own modules. A
`@[csimp]` theorem replaces a constant's code with another constant's. -/
partial def codeProblems (env : Environment) (c : Name) : Array String :=
  go [c] {} #[]
where
  go : List Name → NameSet → Array String → Array String
    | [], _, problems => problems
    | n :: todo, seen, problems =>
      if seen.contains n || (moduleOf? env n).any isLeanModule then go todo seen problems
      else
        let seen := seen.insert n
        match codeProblem env n with
        | some p => go todo seen (problems.push p)
        | none =>
          let used := match env.find? n with
            | some (.defnInfo d) => d.value.getUsedConstants
            | some (.opaqueInfo d) => d.value.getUsedConstants
            | _ => #[]
          let replaced := ((Compiler.CSimp.ext.getState env).map.find? n).map (·.toDeclName)
          go (used.toList ++ replaced.toList ++ todo) seen problems

/-- The axioms a theorem in a spec, or an implementation, may rest on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `c` is closed data: a safe definition whose type and value mention only `Init` and proofs of
propositions that mention only `Init` (such as the length proof in `#v[208, 204, 18, 0]`). -/
def closedData (env : Environment) (c : Name) : Bool :=
  let fromInit (d : Name) := ((env.getModuleIdxFor? d).bind (env.header.moduleNames[·]?)).any
    (`Init).isPrefixOf
  let initProof (d : Name) := match env.find? d with
    | some (.thmInfo t) => t.type.getUsedConstants.all fromInit
    | _ => false
  match env.find? c with
  | some (.defnInfo d) => d.safety == .safe && d.type.getUsedConstants.all fromInit &&
      d.value.getUsedConstants.all fun d => fromInit d || initProof d
  | _ => false

/-- What is wrong with the statement and the proof of the theorem `n`, if anything. -/
def statementProblems (n : Name) (allowed : Name → Bool) : CommandElabM (Array String) := do
  let env ← getEnv
  let some ci := env.find? n | return #[s!"unknown {n}"]
  let mut problems : Array String := #[]
  for c in ci.type.getUsedConstants do
    -- A matcher that Lean makes for a `match` in the statement only takes its arguments apart.
    if Meta.isMatcherCore env c then continue
    match (env.getModuleIdxFor? c).bind (env.header.moduleNames[·]?) with
    | some m =>
      unless allowed m || closedData env c do
        problems := problems.push
          s!"mentions {c} (from {m}, which no #assert_spec_module here has checked)"
    | none => problems := problems.push s!"mentions {c} (from this file)"
  for ax in ← collectAxioms n do
    unless standardAxioms.contains ax do
      problems := problems.push s!"uses the axiom {ax}"
  return problems

/-- The modules that `#assert_spec_module` has checked in this file. -/
initialize checkedSpecs : EnvExtension NameSet ←
  registerEnvExtension (pure {}) (asyncMode := .sync)

/-- `#assert_spec_module M`: see the module docstring. -/
syntax (name := assertSpecModule) "#assert_spec_module " ident : command

@[command_elab assertSpecModule] def elabAssertSpecModule : CommandElab
  | `(#assert_spec_module $m:ident) => do
    let env ← getEnv
    let mod := m.getId
    unless isSpecModule env mod do
      throwError "#assert_spec_module: {mod} is not an imported module of the spec (#spec_packages)"
    let mut problems : Array String := #[]
    -- Report only where the closure leaves the spec, not what lies beyond.
    let specs := (mod :: (importClosure env mod).toList).filter (isSpecModule env)
    for m in specs do
      for imp in (moduleData? env m).map (·.imports) |>.getD #[] do
        unless (`Init).isPrefixOf imp.module || isSpecModule env imp.module ||
            isTheoryModule env imp.module do
          problems := problems.push s!"{m} imports {imp.module}"
      for ci in (moduleData? env m).map (·.constants) |>.getD #[] do
        if let some p := specProblem env ci then
          problems := problems.push p
        if ci matches .thmInfo _ then
          unless isGeneratedTheorem env m ci.name do
            let thmProblems ← statementProblems ci.name
              fun m' => (`Init).isPrefixOf m' || specs.contains m' || isTheoryModule env m'
            problems := problems ++ thmProblems.map (s!"{ci.name}: " ++ ·)
        else
          let cands := theoryOrTheoremsConstants env ci
          unless isTheoremsModule m || cands.isEmpty do
            let outside ← liftTermElabM do
              let keep := (cands.contains ·)
              let t ← constantsOutsideProofs keep ci.type
              let v ← match ci.value? with
                | some v => constantsOutsideProofs keep v
                | none => pure {}
              (t.toList ++ v.toList).filterM fun c => (builtOnTheory c : MetaM Bool)
            for c in outside do
              problems := problems.push
                s!"{ci.name} uses {c} (built on a theory package) outside a proposition or a proof"
          -- The theory packages are not audited, so their proofs may use only the standard axioms.
          if cands.any fun c => (moduleOf? env c).any (isTheoryModule env) then
            for ax in ← collectAxioms ci.name do
              unless standardAxioms.contains ax do
                problems := problems.push s!"{ci.name} uses the axiom {ax}"
    unless problems.isEmpty do
      throwError "#assert_spec_module {mod}:\n{"\n".intercalate problems.toList}"
    modifyEnv fun env => checkedSpecs.modifyState env fun s => specs.foldl (·.insert ·) s
  | _ => throwUnsupportedSyntax

/-- `#assert_implementation c : T`: see the module docstring. -/
syntax (name := assertImplementation) "#assert_implementation " ident " : " term : command

@[command_elab assertImplementation] def elabAssertImplementation : CommandElab
  | `(#assert_implementation $c:ident : $t) => do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo c)
    let env ← getEnv
    let some ci := env.find? n | throwError "#assert_implementation: unknown {n}"
    let t ← liftTermElabM do instantiateMVars (← Term.elabType t)
    unless ci.type == t do
      throwError "#assert_implementation {n}: its type is {ci.type}, not {t}"
    let checked := checkedSpecs.getState env
    let problems ← statementProblems n fun m =>
      (`Init).isPrefixOf m || checked.contains m || isTrustedModule env m
    let problems := problems ++ codeProblems env n
    unless problems.isEmpty do
      throwError "#assert_implementation {n}:\n{"\n".intercalate problems.toList}"
  | _ => throwUnsupportedSyntax

end Spec.Audit
