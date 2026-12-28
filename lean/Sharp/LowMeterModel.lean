module

public import Sharp.Side

@[expose] public section

/-! A separate score board for the prefix carrying one exceptional digit.
Only used mode 1 can reach the central seam. The ordinary links to that
seam are needed solely in mode 1. -/
namespace H30.Cert
open H28.Finite.Rank H30.Finite H30.Wing
variable {F : Board} {c d j h q p x y : Nat} {v w t : List Nat}


def lowMove (F : Board) (c q : Nat) : Prop :=
  Shift false (12-c) (F c q) (F c q) (prize false 12 7 [9] c q q)

def lowNext (c j : Nat) := if c = 1 ∨ 5 < c+j+1 then c+j+1 else 1

def lowCross (F : Board) (c : Nat) : Prop :=
  All (fun j => All (fun h =>
      Slice (11-c) (F c 0) j (F c (lowNext c j)) h)
    (min (5-c) j)) (11-c)

def lowLink (F : Board) (c q : Nat) (span : Nat) : Prop :=
  All (fun d => Insert false (11-c) (F (c+1) q) (F c q) d) (span-(c+1))

def lowPay (F : Board) (c q : Nat) : Prop :=
  Insert false (11-c) (F (c+1) q) (F c 1) (q-(c+1))

structure LowChecked (F : Board) : Prop where
  start : init false 12 5 36 119 (F 5 0) = true
  center : Shift false 12 (F 0 1) (F 0 1) ordinary
  front : All (fun q => lowMove F 1 q) 12
  moves : All (fun i => lowMove F (i+2) 0 ∧ lowMove F (i+2) 1 ∧
    All (fun j => lowMove F (i+2) (j+6)) 6) 3
  cross : All (fun i => lowCross F (i+1)) 4
  last : lowLink F 0 1 5
  normal : All (fun i => All (fun q => lowLink F (i+1) q 5) 1) 3
  keep : All (fun i => All (fun j => lowLink F (i+1) (j+6) 6) 6) 3
  payLast : All (fun j => lowPay F 0 (j+2)) 10
  pay : All (fun i => All (fun j => lowPay F (i+1) (j+6)) 6) 3

end H30.Cert
