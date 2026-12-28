module

public import Sharp.WingModel

@[expose] public section

/-! One low crossing in the 12/7/7 rectangle with both caps [9].
Mode 0 is unused, 1 is spent, and larger numbers are the position plus
digit of the exceptional label still in the protected prefix. -/
namespace H30.Wing
open H30.Finite H28.Finite.Rank


inductive LowReach : Nat → List Nat → Nat → Nat → Prop where
  | start : LowReach 5 ((List.range 12).drop 5) 0 0
  | asc {c v w p q j}
      (before : LowReach c v p q)
      (step : Asc v j w)
      (cap : c = 0 ∨ c+j < (([9] : List Nat)[5-c]?).getD 12) :
      LowReach c w (p + gain j) q
  | low {c y t p x}
      (before : LowReach c (y::t) p 0)
      (pos : 0 < c) (lt : x < y)
      (order : less x t ≤ less y t) (small : less x t ≤ 5-c) :
      LowReach c (x::t) p
        (if c = 1 ∨ 5 < c+less y t+1 then c+less y t+1 else 1)
  | normal {c v p q x}
      (before : LowReach (c+1) v p q) (ordinary : q ≤ 1)
      (digit : less x v ≤ 5-(c+1)) :
      LowReach c (x::v) p q
  | keep {c v p q x}
      (before : LowReach (c+1) v p q) (pos : 0 < c)
      (pending : 6 ≤ q) (upper : q ≤ 12)
      (digit : less x v ≤ 6-(c+1)) :
      LowReach c (x::v) p q
  | pay {c v p q x}
      (before : LowReach (c+1) v p q) (pending : 2 ≤ q)
      (bound : c+1 ≤ q) (upper : q ≤ 12)
      (large : 0 < c → 6 ≤ q) (digit : less x v = q-(c+1)) :
      LowReach c (x::v) p 1

end H30.Wing
