module

import Lean
public section
open Lean

/-! Inspect the single target's constant graph, independently of the
auxiliary roots included in the separate Replay.lean command. -/
namespace Inspect32

partial def walk (env : Environment) (key : Name) : StateT NameSet IO Unit := do
  if (← get).contains key then return
  let some info := env.find? key
    | throw <| IO.userError s!"unresolved constant {key}"
  if info.isUnsafe || info.isPartial then
    throw <| IO.userError s!"unsafe or partial dependency {key}"
  if info.isAxiom && ![`propext, `Classical.choice, `Quot.sound].contains key then
    throw <| IO.userError s!"nonstandard axiom {key}"
  modify (·.insert key)
  for dep in info.getUsedConstantsAsSet do walk env dep
  match info with
  | .inductInfo d =>
    for name in d.all ++ d.ctors do walk env name
  | .ctorInfo d => walk env d.induct
  | .recInfo d =>
    for name in d.all do walk env name
  | _ => pure ()

def inspect (mod root : Name) (tests : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod}] {} (trustLevel := 0)
  unless (env.find? root).any (·.isTheorem) do
    throw <| IO.userError s!"expected a theorem {root}"
  let (_,used) ← (walk env root).run {}
  IO.println s!"SINGLE ROOT {root} reaches {used.toList.length} declarations"
  for test in tests do
    let value := (test.drop 1).toString.toName
    if test.startsWith "+" then
      unless used.contains value do
        throw <| IO.userError s!"missing dependency {value}"
      IO.println s!"uses {value}"
    else if test.startsWith "-" then
      if used.contains value then
        throw <| IO.userError s!"unwanted dependency {value}"
      IO.println s!"excludes {value}"
    else
      throw <| IO.userError s!"expected +name or -name, received {test}"

end Inspect32

def main (args : List String) : IO Unit := do
  match args with
  | mod :: root :: tests => Inspect32.inspect mod.toName root.toName tests
  | _ => throw <| IO.userError "usage: Dependency32.lean Module Root [+name|-name ...]"
