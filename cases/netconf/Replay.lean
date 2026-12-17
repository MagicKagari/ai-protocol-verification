import Lean
import Lean.Replay

/-! Recheck each library module in dependency order against its own imports.
    Keeping module boundaries avoids collisions between private helpers with
    the same user-facing name in two different files. -/
open Lean

def recheck (mod : Name) (data : ModuleData) : IO Nat := do
  let base ← importModules data.imports {} (trustLevel := 0)
  let mut delta : Std.HashMap Name ConstantInfo := {}
  let mut proofs : Nat := 0
  let mut skipped : Nat := 0
  for ci in data.constants do
    if let .thmInfo _ := ci then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unchecked theorem {ci.name}")
      proofs := proofs + 1
    if ci.isUnsafe || ci.isPartial then
      skipped := skipped + 1
    else
      if let .axiomInfo _ := ci then throw (IO.userError s!"Unexpected axiom {ci.name}")
      delta := delta.insert ci.name ci
  let checked ← Lean.Environment.replay delta base
  for (n,_) in delta do
    if !checked.constants.contains n then throw (IO.userError s!"Missing after replay: {n}")
  IO.println s!"{mod} OK  checked={delta.size}  theorem-declarations={proofs}  excluded-unsafe-or-partial={skipped}"
  return proofs

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let root ← match args with
    | [] => pure `Netconf
    | ["study"] => pure `Phase1
    | ["phase2"] => pure `Phase2
    | ["phase3"] => pure `Phase3
    | ["sessions"] => pure `Sessions
    | ["lockstudy"] => pure `Locks
    | ["timers"] => pure `Timers
    | ["accessstudy"] => pure `Access
    | ["liveness"] => pure `Liveness
    | ["rpcstudy"] => pure `Rpc4
    | _ => throw (IO.userError "Expected no argument, study, phase2, phase3, sessions, lockstudy, timers, accessstudy, liveness or rpcstudy")
  let lib ← importModules #[{module := root}] {} (trustLevel := 0)
  let mut proofs : Nat := 0
  for mod in lib.header.moduleNames, data in lib.header.moduleData do
    if root.isPrefixOf mod then
      proofs := proofs + (← recheck mod data)
  if proofs == 0 then throw (IO.userError "Missing project theorems")
  IO.println s!"Kernel replay OK. {proofs} theorem declarations including generated ones. No new logical axioms."
