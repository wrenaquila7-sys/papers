import Pinned
import WalkAll

open Lean

/-- In the conditional proof, check the reachable declaration bodies and
    types even when the full GRH proof has been imported into the environment. -/
def separate (e : Environment) (id : Name) : IO Unit := do
  let s := ((FullClosure.add e.checked.get id).run {}).2
  let mut ns : NameSet := {}
  for n in s.visited.toList do
    let some idx := e.getModuleIdxFor? n | throw (IO.userError s!"No module for {n}")
    let m := e.header.moduleNames[idx.toNat]!
    if [`Main,`New,`Lib].contains m.getRoot then
      throw (IO.userError s!"Unexpected proof dependency {n} from {m}")
    if m.getRoot == `Statements then ns := ns.insert n
  IO.println s!"{id} excludes Main, New and Lib. References to Statements: {ns.toList}"

run_cmd FullClosure.check (← Lean.getEnv) `NinthRoot.all_results
run_cmd separate (← Lean.getEnv) `NinthRoot.all_results
run_cmd FullClosure.check (← Lean.getEnv) `NinthRoot.trial_11087
run_cmd separate (← Lean.getEnv) `NinthRoot.trial_11087
run_cmd FullClosure.check (← Lean.getEnv) `NinthRoot.pinned
