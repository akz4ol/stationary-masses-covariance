import Lean.CoreM
import Lean.Replay
open Lean
unsafe def main (args : List String) : IO Unit := do
  let names := args.map String.toName
  let mut targets : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut seen := 0
  for m in names do
    let path ← findOLean m
    let parts ← readModuleDataParts #[path]
    let some (data, _) := parts[0]? | throw <| IO.userError "no data"
    if data.isModule then throw <| IO.userError s!"unexpected module system {m}"
    for i in data.imports do
      if !names.contains i.module && !targets.contains i then targets := targets.push i
    for n in data.constNames, ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"compilerExcluded {m} {n} unsafe={ci.isUnsafe} partial={ci.isPartial}"
        continue
      if let some prior := decls[n]? then
        unless prior.type == ci.type do throw <| IO.userError s!"type mismatch {n}"
        unless prior.value? == ci.value? do throw <| IO.userError s!"body mismatch {n}"
        IO.println s!"duplicate {n} identical body={prior.value? == ci.value?}"
      decls := decls.insert n ci
      seen := seen + 1
    IO.println s!"input {m} {data.constNames.size} {path}"
  let (_, st) ← importModulesCore targets |>.run
  let env ← finalizeImport st targets {} 0 false false (isModule := true)
  for m in names do
    if env.header.moduleNames.contains m then throw <| IO.userError s!"already imported {m}"
  IO.println s!"Checking {decls.size} distinct constants from {seen} entries"
  let checked ← env.replay decls
  for (n, _) in decls do
    if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"missing {n}"
  IO.println s!"PASS {names.length} modules, {decls.size} constants"
