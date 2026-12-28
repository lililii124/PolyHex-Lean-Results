import Lean.Replay
import Lean.Util.CollectAxioms

/-!
A supplementary runner, kept outside the project imports.

Only the external libraries are imported into the initial environment.
Local modules are read as data. Definitions and theorems go through addDeclCore
with a larger step budget for the finite certificates. Other declarations
use Lean.Environment.replay. The dependency walk starts at
every local theorem, including generated theorems.
-/
open Lean

def checkClosure (env : Environment) (names : Array Name) : IO Unit := do
  let mut todo := names
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Non-kernel dependency {n}"
    if let .axiomInfo _ := ci then
      axioms := axioms.insert n
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
        throw <| IO.userError s!"Additional axiom {n}"
    for m in ci.getUsedConstantsAsSet do
      unless seen.contains m do todo := todo.push m
  IO.println s!"Transitive dependencies including roots {seen.toList.length}"
  IO.println s!"Axioms {axioms.toList.map Name.toString |>.mergeSort}"

abbrev Declarations := Std.HashMap Name ConstantInfo

/-- Replay a module in dependency order. Inductive packages, constructors
and recursors stay together. Only inductive packages independent
of every pending definition and theorem can pass to the built-in replay routine. -/
def ordinary : ConstantInfo → Option Declaration
  | .thmInfo info => some (.thmDecl info)
  | .defnInfo info => some (.defnDecl info)
  | .opaqueInfo info => some (.opaqueDecl info)
  | _ => none

def replayModule (source : Name) (start : Environment) (ds : Declarations) : IO Environment := do
  let mut env := start
  let mut remaining := ds
  let mut uses : Std.HashMap Name NameSet := {}
  for (n, c) in ds do
    uses := uses.insert n c.getUsedConstantsAsSet
  while !remaining.isEmpty do
    let before := remaining.size
    let mut blocked : NameSet := {}
    for (n,c) in remaining do
      if (ordinary c).isSome then blocked := blocked.insert n
    repeat
      let mut grew := false
      for (n,_) in remaining do
        unless blocked.contains n do
          for d in uses[n]! do
            if blocked.contains d then
              blocked := blocked.insert n
              grew := true
              break
      if !grew then break
    let mut pack : Declarations := {}
    for (n,c) in remaining do
      if !blocked.contains n then
        pack := pack.insert n c
        remaining := remaining.erase n
    if !pack.isEmpty then
      -- Inductive packages use the standard replay budget in a separate
      -- worker. Large computations from ordinary declarations cannot
      -- consume that worker's heartbeat allowance.
      let worker ← IO.asTask (env.replay pack) (prio := Task.Priority.dedicated)
      match ← IO.wait worker with
      | .ok checked => env := checked
      | .error e => throw <| IO.userError s!"Inductive package failure in {source} {e}"
    repeat
      let mut progress := false
      for (n,c) in remaining do
        let some decl := ordinary c | continue
        let mut ready := true
        for d in uses[n]! do
          unless env.contains d do
            ready := false
            break
        if ready then
          match env.addDeclCore 4000000000 decl none with
          | .ok next => env := next
          | .error ex =>
            let msg ← (ex.toMessageData {}).toString
            throw <| IO.userError s!"Kernel rejected {source} {n} {msg}"
          remaining := remaining.erase n
          progress := true
      if !progress then break
    if before == remaining.size then
      throw <| IO.userError s!"Unresolved kernel dependencies in {source} {remaining.keys.take 5}"
  return env

def main (args : List String) : IO Unit := do
  let [dir, list] := args | throw <| IO.userError "Expected an object directory and a module list"
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.readFile list).splitOn "\n").map (·.trim) |>.filter (· != "")
  let names := names.map String.toName
  if names.isEmpty then throw <| IO.userError "Empty project"
  let mut groups : Array (Name × Declarations) := #[]
  let mut ext : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut duplicates := 0
  let mut skipped := 0
  let mut theoremCount := 0
  let mut roots : Array Name := #[]
  for n in names do
    let mut here : Declarations := {}
    let file := (System.FilePath.mk dir) / (n.toString ++ ".olean")
    let (data, _) ← readModuleData file
    for dep in data.imports do
      unless names.contains dep.module || ext.any (·.module == dep.module) do
        ext := ext.push dep
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        let stages := ["._cstage", "._spec_", "._elambda_", "._unsafe_rec"]
        unless !c.isTheorem && stages.any (fun marker =>
            (c.name.toString.splitOn marker).length > 1) do
          throw <| IO.userError s!"Unexpected unsafe or partial declaration {c.name}"
        IO.println s!"CompilerAux {n} {c.name}"
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Project axiom {c.name}"
      if let some old := decls[c.name]? then
        unless old.isTheorem && c.isTheorem && old.type == c.type &&
            old.levelParams == c.levelParams && old.value? == c.value? do
          throw <| IO.userError s!"Conflicting project declaration {c.name}"
        duplicates := duplicates + 1
      else
        decls := decls.insert c.name c
        here := here.insert c.name c
        if c.isTheorem then theoremCount := theoremCount + 1
        if c.isTheorem then roots := roots.push c.name
        if groups.size >= 519 then
          IO.println s!"Local {n} {c.name}"
          unless c.isTheorem do roots := roots.push c.name
    groups := groups.push (n, here)
  IO.println s!"Project modules {names.length}"
  IO.println s!"Repeated theorem records {duplicates}"
  IO.println s!"Compiler-stage auxiliaries excluded {skipped}"
  IO.println s!"Distinct project declarations {decls.size}"
  IO.println s!"Theorem declarations {theoremCount}"
  IO.println s!"Closure roots {roots.size}"
  let base ← importModules ext {} (trustLevel := 0)
  for n in names do
    if (base.getModuleIdx? n).isSome then throw <| IO.userError s!"Imported project module {n}"
  for (n, _) in decls do
    if base.contains n then throw <| IO.userError s!"Already present {n}"
  let mut env := base
  let trace ← IO.getEnv "POLYHEX_REPLAY_LOG"
  for (n, group) in groups do
    if let some path := trace then
      let used ← IO.getNumHeartbeats
      IO.FS.withFile path .append fun h => h.putStrLn s!"{n} {used}"
    env ← replayModule n env group
  for (n, _) in decls do
    unless env.contains n do throw <| IO.userError s!"Skipped {n}"
  IO.println "Kernel replay passed"
  checkClosure env roots
