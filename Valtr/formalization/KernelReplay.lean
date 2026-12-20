import Lean
import Lean.Replay

/-! 在只导入外部依赖的环境中重新交给 Lean 内核检查本地声明。 -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw <| IO.userError "Specify local module names"
  let localNames := args.map String.toName
  let mut deps : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut skipped := 0
  for mod in localNames do
    let (m, _) ← readModuleData (← findOLean mod)
    if m.isModule then
      throw <| IO.userError s!"This checker expects a non-module-system olean for {mod}"
    for i in m.imports do
      if !localNames.contains i.module && !deps.any (fun j ↦ i.module == j.module) then
        deps := deps.push i
    for c in m.constants do
      match c with
      | .axiomInfo _ => throw <| IO.userError s!"Local axiom {c.name}"
      | .thmInfo _ => theorems := theorems + 1
      | _ => pure ()
      if c.isUnsafe || c.isPartial then
        skipped := skipped + 1
      else
        if cs.contains c.name then
          throw <| IO.userError s!"Duplicate local declaration {c.name}"
        cs := cs.insert c.name c
    IO.println s!"Read {mod} ({m.constants.size} entries)"
  if theorems == 0 then throw <| IO.userError "No theorems in local objects"
  let env ← importModules deps {} (trustLevel := 0)
  for (n, _) in cs.toList do
    if (env.find? n).isSome then throw <| IO.userError s!"Already imported {n}"
  IO.println s!"External root imports {deps.size}. Local axioms 0."
  IO.println s!"Safe declarations {cs.size}, theorems {theorems}, unsafe/partial skipped {skipped}."
  let finalEnv ← env.replay cs
  for (n, _) in cs.toList do
    if (finalEnv.find? n).isNone then throw <| IO.userError s!"Missing {n} after replay"
  IO.println s!"PASS Lean.Environment.replay ({localNames.length} local modules)"

