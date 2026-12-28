module

public import Sharp.Rules
public import Sharp.DryReverse
public import H28.Finite.Rank

@[expose] public section

/-! At a cut c in position 12−shift we retain only the active suffix.
Shrinking the cut inserts a digit at its front. A zero cut collects
the central columns, for which we use the uniform upper score at j ≤ 3. -/
namespace H30.Wing
open H30.Finite H28.Finite.Rank

def reserve (k a : Nat) (X : List Nat) :=
  if (X[0]?).getD k ≤ 10-a ∧ (X[1]?).getD k ≤ 10-a then 10-a else 12-a

def frontCap (k : Nat) (X : List Nat) := max ((X[0]?).getD k) ((X[1]?).getD k)

def stepOK (strict : Bool) (c j q q' : Nat) : Prop :=
  if strict = true ∧ 0 < c ∧ j ≤ 3 then
    if j = 2 then q ≠ 1 ∧ q' = 1 else q = 1 ∧ q' = 2
  else q' = q

def gain (j : Nat) := if j ≤ 3 then 1 else 0

inductive Reach (k a : Nat) (X : List Nat) (strict : Bool) :
    Nat → List Nat → Nat → Nat → Prop where
  | start : Reach k a X strict (12-a) ((List.range k).drop (12-a)) 0 0
  | asc {c v w p q q' j}
      (before : Reach k a X strict c v p q)
      (step : Asc v j w)
      (cap : c = 0 ∨ c+j < (X[12-a-c]?).getD k)
      (phase : stepOK strict c j q q') :
      Reach k a X strict c w (p + gain j) q'
  | release {c v p q x}
      (before : Reach k a X strict (c+1) v p q)
      (digit : less x v ≤ reserve k a X - (c+1))
      (close : q ≠ 2) :
      Reach k a X strict c (x::v) p 0

/-- The digits after the first two columns stay within the touched prefix. -/
def Support (d : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | c, x::xs => (less x xs = 0 ∨ c+1+less x xs ≤ d) ∧ Support d (c+1) xs

end H30.Wing
