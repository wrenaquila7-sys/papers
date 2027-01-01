import Lean

/- Check actual declarations directly, without the persistent axiom table.
   Legacy import of this tool exposes the full environment. -/
namespace FullClosure
open Lean
structure Reachable where
  visited : NameSet := {}
  axioms : Array Name := #[]
  unresolved : Array Name := #[]

partial def add (e : Lean.Kernel.Environment) (id : Name) : StateM Reachable Unit := do
  if (← get).visited.contains id then return
  modify fun s => {s with visited := s.visited.insert id}
  if let some decl := e.find? id then
    if decl matches .axiomInfo _ then
      modify fun s => {s with axioms := s.axioms.push id}
    for sub in decl.getUsedConstantsAsSet do
      add e sub
  else
    modify fun s => {s with unresolved := s.unresolved.push id}

def check (e : Lean.Environment) (id : Name) : IO Unit := do
  let result := ((add e.checked.get id).run {}).2
  IO.println s!"{id}  constants {result.visited.size}  missing {result.unresolved.size}  axioms {result.axioms.size}"
  if !result.unresolved.isEmpty then IO.println (result.unresolved.take 10)
  for n in result.axioms.take 15 do
    let some idx := e.getModuleIdxFor? n | throw (IO.userError s!"No module for {n}")
    IO.println s!"   {n} from {e.header.moduleNames[idx.toNat]!}"
  unless result.unresolved.isEmpty && result.axioms.size == 3 &&
         result.axioms.all (fun n => [``propext,``Classical.choice,``Quot.sound].contains n) do
    throw (IO.userError s!"Check required for {id}")

end FullClosure
