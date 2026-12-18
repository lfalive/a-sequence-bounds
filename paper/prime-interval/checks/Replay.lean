import Lean.Replay
import Lean.CoreM

/- Run the kernel checker for PrimeInterval over Mathlib.
   Derived from ReplayBatch.lean and LeanChecker.lean by Kim Morrison and
   Sebastian Ullrich, Apache-2.0. This program is separate from the proof. -/
open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unless args.isEmpty do throw (IO.userError "no arguments expected")
  let root := `PrimeInterval
  let bases : List Name := [`Mathlib]
  let count := 9
  let args := ["PrimeInterval.central", "PrimeInterval.full", "PrimeInterval.simultaneous", "PrimeInterval.simultaneous_wide"]
  Lean.withImportModules (bases.toArray.map fun m => {module := m}) {} fun env => do
    let mut todo := [root]
    let mut visited : NameSet := {}
    let mut decls : Std.HashMap Name ConstantInfo := {}
    while !todo.isEmpty do
      let mod := todo.head!
      todo := todo.tail!
      if visited.contains mod then continue
      visited := visited.insert mod
      let f ← findOLean mod
      let mut fs := #[f]
      let server := OLeanLevel.server.adjustFileName f
      if ← server.pathExists then
        fs := fs.push server
        let priv := OLeanLevel.private.adjustFileName f
        if ← priv.pathExists then fs := fs.push priv
      let parts ← readModuleDataParts fs
      if h : parts.size = 0 then throw (IO.userError "empty module") else
      let md := parts[parts.size-1].1
      for i in parts[0].1.imports do
        if !env.header.moduleNames.contains i.module then todo := i.module :: todo
      for name in md.constNames, ci in md.constants do
        if (env.toKernelEnv.find? name).isSome then
          if env.toKernelEnv.find? name != some ci then
            throw (IO.userError s!"redeclared {name}")
        else
          if let some old := decls[name]? then
            unless old == ci do throw (IO.userError s!"conflicting declaration {name}")
          decls := decls.insert name ci
    IO.println s!"Loaded {visited.toList.length} modules with {decls.size} declarations"
    if visited.toList.length != count then throw (IO.userError s!"expected {count} extension modules")
    let replayed ← env.toKernelEnv.replay decls
    for target in args do
      let .some (.thmInfo th) := decls[target.toName]? | throw (IO.userError s!"missing theorem {target}")
      unless replayed.find? th.name == some (.thmInfo th) do
        throw (IO.userError s!"theorem not replayed: {target}")
    IO.println s!"PASS kernel replay of {args.length} selected theorems ending at {root}"