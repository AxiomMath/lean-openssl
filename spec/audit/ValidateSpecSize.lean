/-!
# Validate the spec size

Checks `spec/spec_size.csv` (the lines per spec folder and file of `spec/`) or, with `--update`,
writes it. No Lake library contains this file: Lake does not track the files it reads, so a cached
build would not see a change to them.
-/

namespace Spec.SpecSize

/-- Lines of `.lean` files: all, and in theorems files. -/
structure Counts where
  all : Nat := 0
  theorems : Nat := 0

def Counts.add (a b : Counts) : Counts := ⟨a.all + b.all, a.theorems + b.theorems⟩

/-- A CSV row: the name, all lines, and the lines outside theorems files. -/
def Counts.row (c : Counts) (name : String) : String := s!"{name},{c.all},{c.all - c.theorems}"

def header : String := "part,all,no theorems"

/-- The counts of one `.lean` file. -/
def countFile (path : System.FilePath) : IO Counts := do
  let n := (← IO.FS.lines path).size
  return { all := n, theorems := if path.fileName.any (·.endsWith "Theorems.lean") then n else 0 }

/-- The counts of the `.lean` files under `dir`, without `.lake` directories. -/
def countDir (dir : System.FilePath) : IO Counts := do
  let files ← dir.walkDir (enter := fun p => pure (p.fileName != some ".lake"))
  let mut c : Counts := {}
  for f in files do
    if f.extension == some "lean" then
      c := c.add (← countFile f)
  return c

/-- The entries of `dir`, sorted by name. -/
def sortedEntries (dir : System.FilePath) : IO (Array IO.FS.DirEntry) :=
  return (← dir.readDir).qsort (·.fileName < ·.fileName)

/-- A group folder (such as `hash`) holds spec folders and no `.lean` file of its own. -/
def isGroup (dir : System.FilePath) : IO Bool := do
  let entries ← dir.readDir
  return entries.any (·.path.extension != some "lean") &&
    !entries.any (·.path.extension == some "lean")

/-- The CSV for `spec`: one row per spec folder (`group/folder` inside a group folder) and file,
excluding the audit tools and generated data, then the total. -/
def csv (spec : System.FilePath) : IO String := do
  let mut rows := #[header]
  let mut total : Counts := {}
  for e in ← sortedEntries spec do
    if e.fileName == "audit" || e.fileName == "generated" then continue
    let parts ← if ← e.path.isDir then
        if ← isGroup e.path then
          (← sortedEntries e.path).filterMapM fun s => do
            if ← s.path.isDir then
              return some (s!"{e.fileName}/{s.fileName}", ← countDir s.path)
            else return none
        else pure #[(e.fileName, ← countDir e.path)]
      else if e.path.extension == some "lean" then pure #[(e.fileName, ← countFile e.path)]
      else pure #[]
    for (name, c) in parts do
      if c.all > 0 then
        rows := rows.push (c.row name)
        total := total.add c
  rows := rows.push (total.row "total")
  return "\n".intercalate rows.toList ++ "\n"

end Spec.SpecSize

def main (args : List String) : IO UInt32 := do
  let spec : System.FilePath := "spec"
  let file := spec / "spec_size.csv"
  unless ← spec.isDir do
    IO.eprintln "ValidateSpecSize: no spec/ here; run it from the repository root"
    return 2
  let new ← Spec.SpecSize.csv spec
  match args with
  | ["--update"] =>
    IO.FS.writeFile file new
    IO.println s!"wrote {file}"
    return 0
  | [] =>
    let old ← if ← file.pathExists then IO.FS.readFile file else pure ""
    if old == new then
      IO.println s!"{file} is up to date"
      return 0
    let oldRows := old.splitOn "\n"
    let newRows := new.splitOn "\n"
    IO.eprintln s!"{file} does not match spec/. Run `make spec-size-update` and commit it."
    for r in oldRows do
      unless r.isEmpty || newRows.contains r do IO.eprintln s!"- {r}"
    for r in newRows do
      unless r.isEmpty || oldRows.contains r do IO.eprintln s!"+ {r}"
    return 1
  | _ =>
    IO.eprintln "usage: lean --run spec/audit/ValidateSpecSize.lean [--update]"
    return 2
