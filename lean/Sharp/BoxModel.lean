module

public import Sharp.BoxMove

@[expose] public section

/-! Suffix certificate format with an optional forbidden mask on the first face.
The positions supplied by a certificate must equal the full local alphabet. -/
namespace H30.Cert
open H28.Finite.Bytes H28.Finite.Rank H30.Finite


def boxFits (a b : Nat) (X Y : List Nat) (c : Col) (i : Nat) : Bool :=
  match if c.second then Y[c.shift-b]? else X[c.shift-a]? with
  | some n => decide (i < n)
  | none => true

def boxPositions (k a b e : Nat) (X Y : List Nat) (ban : Nat) (c : Col) : List Nat :=
  (List.range k).filter fun i =>
    c.allows i && boxFits a b X Y c i &&
    (decide (c.shift+i ≠ 12) || (!c.second && decide (0 < e))) &&
    ((ban &&& Align.bandMask (faceScript false [c.event i])) == 0)

/-- The terminal value is biased by 32. This only has to hold on the
required reverse permutation. Off that endpoint no condition is needed. -/
inductive BoxTables (k a b e : Nat) (X Y : List Nat) (ban : Nat) :
    List Col → Nat → Nat → Prop where
  | nil {p} (bias : 32 ≤ unit p (rank (List.range k).reverse)) :
      BoxTables k a b e X Y ban [] p p
  | cons {c cs p u q v positions}
      (all : boxPositions k a b e X Y ban c = positions)
      (ok : boxTest k c.shift positions p u q v = true)
      (next : BoxTables k a b e X Y ban cs q v) :
      BoxTables k a b e X Y ban (c :: cs) p u

inductive BoxProof (k a b e : Nat) (X Y : List Nat) (ban price : Nat) : Prop where
  | intro {p u} (limit : k ≤ 10) (few : e ≤ 1)
    (tables : BoxTables k a b e X Y ban (columns k a b none 0) p u)
    (start : unit (takePrice p u e) (rank (List.range k)) ≤ price+32) :
    BoxProof k a b e X Y ban price

end H30.Cert
