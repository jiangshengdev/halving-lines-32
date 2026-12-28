module

public import Sharp.Rules
public import Sharp.JoinRowsCore

@[expose] public section

/-! A small-group table entry simultaneously certifies an upper bound
on both sides' internal score and a subset of required first-face cells.
Only the two neighbor gates on the first face are used. -/
namespace H30.Join
open H30.Finite

structure Entry where
  u : Nat
  val : Nat
  r0 : Nat
  r1 : Nat
  deriving Repr, DecidableEq

structure Small where
  k : Nat
  a : Nat
  e : Nat
  x : List Nat
  cutoff : Nat
  limit : Nat
  entries : List Entry
  deriving Repr, DecidableEq

def Small.Sound (r : Small) : Prop :=
  ∀ {hs : List Hit}, Projection r.k r.a 12 none 0 hs →
    capOnBothSides r.a 12 r.x (Budget.bar r.k r.x) hs →
    faceLow false hs = r.e → faceLow true hs = 0 →
    r.cutoff ≤ three hs → three hs ≤ r.limit →
    ∃ z ∈ r.entries, (z.u &&& Align.bandMask (faceScript false hs)) = z.u ∧ three hs ≤ z.val

def Small.arc (r : Small) (z : Entry) (t : Nat) : Arc :=
  ⟨r.a,r.k,12,r.x,t,z.u,0,if t = 0 then z.r0 else z.r1⟩

def Small.arcs (r : Small) : List Arc :=
  r.entries.flatMap fun z => (List.range r.x.length).map fun t => r.arc z t

end H30.Join
