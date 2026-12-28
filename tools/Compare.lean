module

import Lake.Check.Compare
import Lake.Check.Axioms

/- Apply the exported-statement and axiom checks of Lean 4.37.0's Lake
comparator. The two checking kernels run separately, on this very export.
The external specification is never imported by the proof. -/
public section
open Lean

private def readExport (path : System.FilePath) : IO LeanExport.ExportedEnv :=
  IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)

def main (args : List String) : IO Unit := do
  let [lhs, rhs] := args | throw (IO.userError "expected Challenge.jsonl and Solution.jsonl")
  let challenge ← readExport lhs
  let solution ← readExport rhs
  let targets := #[`H32.halving_lines_32_exact]
  let permitted := #[`propext, `Quot.sound, `Classical.choice]
  let primitives := #[`Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div,
    `Nat.mod, `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft,
    `Nat.shiftRight, `String.ofList, `Char.ofNat, `List, `eagerReduce, `Nat,
    `String, `String.mk, `Char, `optParam, `autoParam, `semiOutParam, `outParam]
  IO.ofExcept <| Lake.Check.compareAt challenge solution (targets ++ permitted) #[] primitives
  IO.ofExcept <| Lake.Check.checkAxioms solution targets #[] permitted
  for (key, c) in solution.constMap do
    if c.isAxiom && !permitted.contains key then
      throw (IO.userError s!"Unexpected exported axiom {key}")
    if c.isUnsafe || c.isPartial then
      throw (IO.userError s!"Unsupported declaration {key}")
  IO.println s!"PASS Lake statement and axiom checks for {targets[0]!}, {solution.constMap.size} exported declarations"
