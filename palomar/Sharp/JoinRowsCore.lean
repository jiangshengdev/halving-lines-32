module

public import Sharp.AlignBand
public import Sharp.BudgetEnum

@[expose] public section

/-! Raw alignment bounds. Six-bit entries use zero for impossible endpoints
and otherwise store a strict upper bound for the mixed score. -/
namespace H30.Join

def index : List Nat → Nat
  | [i] => i
  | [i,j] => Lengths.pairs (j+1)+i
  | _ => 0

structure Arc where
  a : Nat
  k : Nat
  b : Nat
  x : List Nat
  ticket : Nat
  u : Nat
  v : Nat
  packed : Nat
  deriving Repr, DecidableEq

def Arc.atEnd (r : Arc) (y : List Nat) := (r.packed >>> (6 * index y)) % 64

def Arc.Sound (r : Arc) : Prop :=
  ∀ y ∈ Budget.vectors r.b r.x.length, ∀ score,
    Align.AcceptsBand r.a r.k r.b r.x.length r.ticket r.x y r.u r.v score →
    score < r.atEnd y

end H30.Join
