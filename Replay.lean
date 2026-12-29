import Lean.Replay

/-!
Run `lake env lean --run Replay.lean` after the build.
Replay the project's declarations in the kernel over the external imports.
Verify.lean checks the axiom dependencies and the compiler-generated implementations.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut modules := #[`ParabolicCurvature]
  for file in ← System.FilePath.walkDir "ParabolicCurvature" do
    if file.extension == some "lean" then
      modules := modules.push (String.intercalate "." (file.withExtension "").components).toName
  let mut external : NameSet := {}
  let mut defs : Std.HashMap Name ConstantInfo := {}
  let mut implementations : Nat := 0
  let mut repeated : Nat := 0
  for mod in modules do
    let file ← findOLean mod
    let privateFile := OLeanLevel.private.adjustFileName file
    let files := if ← privateFile.pathExists then
      #[file, OLeanLevel.server.adjustFileName file, privateFile]
    else #[file]
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw <| IO.userError s!"Cannot load {mod}"
    for dep in data.imports do
      unless (`ParabolicCurvature).isPrefixOf dep.module do
        external := external.insert dep.module
    for ci in data.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {ci.name}"
      if let some prev := defs[ci.name]? then
        unless prev == ci do throw <| IO.userError s!"Different declarations for {ci.name}"
        repeated := repeated + 1
        continue
      if ci.isUnsafe || ci.isPartial then implementations := implementations + 1
      defs := defs.insert ci.name ci
  IO.println s!"Found {repeated} repeated entries with identical declarations."
  let imports := external.toList.toArray.map fun n => ({ module := n } : Import)
  let env ← importModules imports {}
  for mod in env.header.moduleNames do
    if (`ParabolicCurvature).isPrefixOf mod then throw <| IO.userError s!"Circular import {mod}"
  -- Separate modules may request the same automatically generated equation lemma.
  let mut shared : Nat := 0
  for (n, ci) in defs do
    if let some prev := env.find? n then
      unless prev == ci do throw <| IO.userError s!"Inconsistent imported declaration {n}"
      IO.println s!"Identical declaration in the imports: {n}"
      defs := defs.erase n
      shared := shared + 1
  IO.println s!"Declarations identical to external imports: {shared}."
  IO.println s!"Replaying {modules.size} modules over {imports.size} direct external imports."
  let checked ← env.toKernelEnv.replay defs
  for (n, ci) in defs do
    unless ci.isUnsafe || ci.isPartial do
      if (checked.find? n).isNone then throw <| IO.userError s!"Missing {n} after replay"
  IO.println s!"Kernel replay passed for {defs.size - implementations} declarations."
  IO.println s!"Lean omitted {implementations} runtime implementations."
