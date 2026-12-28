module

public meta import Lean.Elab.Term

@[expose] public section

/-! Elaboration helper. It can propose only raw natural literals. No part of
the helper is used to justify the inequalities, or needed in kernel replay. -/
namespace H30.Input
open Lean Elab Term

private meta def read (a : ByteArray) : Nat := Id.run do
  let n := a.size
  let mut level : Array Nat := Array.mkEmpty ((n+127)/128)
  for b in [:((n+127)/128)] do
    let mut v := 0
    for k in [:16] do
      let lo := 128*b + 8*(15-k)
      let mut z : UInt64 := 0
      for t in [:8] do
        let i := lo + (7-t)
        z := z <<< 8 ||| (if h : i < n then a[i].toUInt64 else 0)
      v := (v <<< 64) + z.toNat
    level := level.push v
  let mut bits := 1024
  for _ in [:n.log2+1] do
    if level.size ≤ 1 then break
    let mut next : Array Nat := Array.mkEmpty ((level.size+1)/2)
    for i in [:((level.size+1)/2)] do
      next := next.push (level[2*i]! + (level[2*i+1]?.getD 0 <<< bits))
    level := next
    bits := 2*bits
  return level[0]?.getD 0

elab "priceLE% " path:str : term => do
  let parent := (System.FilePath.mk (← getFileName)).parent.getD "."
  let bytes ← IO.FS.readBinFile (parent / path.getString)
  return mkRawNatLit (read bytes)

end H30.Input
