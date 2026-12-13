import Lean
open Lean
def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut total := 0
  let mut count := 0
  for m in mods do
    let (data, _) ← readModuleData (← findOLean m.toName)
    let base ← importModules data.imports {}
    let mut names : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if !c.isUnsafe && !c.isPartial then
        if let .axiomInfo _ := c then throw <| IO.userError s!"local axiom {c.name}"
        names := names.insert c.name c
        if c.isTheorem then count := count + 1
    let result ← Environment.replay names base
    for (n,c) in names.toList do
      if c.isTheorem then
        if (result.find? n).isNone then
          throw <| IO.userError s!"missing theorem {n}"
        let (_, info) := ((Lean.CollectAxioms.collect n).run result).run {}
        for a in info.axioms do
          unless a == `propext || a == `Classical.choice || a == `Quot.sound do
            throw <| IO.userError s!"nonstandard axiom {a} in {n}"
        IO.println s!"AXIOMS {m} {n}: {info.axioms.toList}"
    IO.println s!"Replay {m}: {names.size} safe declarations"
    total := total + names.size
  IO.println s!"Replay OK: {mods.length} modules, {total} safe declarations, {count} theorem declarations including generated ones."
