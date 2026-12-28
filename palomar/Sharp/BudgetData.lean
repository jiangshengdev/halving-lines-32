module

public import Sharp.Vector

@[expose] public section

/-! Literal parameters for the three-group classification at 30.
Each box is a one-group obligation for the ascending-path argument.
It may also be used after swapping the two outward faces. -/
namespace H30.Budget

def within : List Nat → List Nat → Bool
  | [], [] => true
  | u::x, v::y => decide (u ≤ v) && within x y
  | _, _ => false

structure Box where
  k : Nat
  a : Nat
  b : Nat
  e : Nat
  f : Nat
  X : List Nat
  Y : List Nat
  price : Nat
  deriving DecidableEq, Repr

def Box.direct (w : Box) (k a b e f : Nat) (x y : List Nat) : Bool :=
  w.k == k && w.a == a && w.b == b && w.e == e && w.f == f &&
    within x w.X && within y w.Y

def Box.fits (w : Box) (k a b e f : Nat) (x y : List Nat) : Bool :=
  w.direct k a b e f x y || w.direct k b a f e y x

def boxes : List Box := [
  ⟨8,8,9,0,0,[2, 2],[6, 6],20⟩,
  ⟨8,8,9,0,0,[2, 3],[5, 6],21⟩,
  ⟨8,8,9,0,0,[2, 4],[4, 6],21⟩,
  ⟨8,8,9,0,0,[2, 5],[3, 6],21⟩,
  ⟨8,8,9,0,0,[2, 6],[2, 6],21⟩,
  ⟨8,8,9,0,0,[3, 3],[5, 5],20⟩,
  ⟨8,8,9,0,0,[3, 4],[4, 5],20⟩,
  ⟨8,8,9,0,0,[3, 5],[3, 5],20⟩,
  ⟨8,8,9,0,0,[3, 6],[2, 5],20⟩,
  ⟨8,8,9,0,0,[4, 4],[4, 4],20⟩,
  ⟨8,8,9,0,0,[4, 5],[3, 4],20⟩,
  ⟨8,8,9,0,0,[4, 6],[2, 4],20⟩,
  ⟨8,8,9,0,0,[5, 5],[3, 3],20⟩,
  ⟨8,8,9,0,0,[5, 6],[2, 3],20⟩,
  ⟨8,8,9,0,0,[6, 6],[2, 2],20⟩,
  ⟨8,9,9,0,1,[2],[6],22⟩,
  ⟨8,9,9,0,1,[3],[5],22⟩,
  ⟨8,9,9,0,1,[4],[4],22⟩,
  ⟨8,9,9,0,1,[5],[3],22⟩,
  ⟨8,9,9,0,1,[6],[2],22⟩,
  ⟨9,8,9,0,1,[2],[7],28⟩,
  ⟨9,8,9,0,1,[3],[6],27⟩,
  ⟨9,8,9,0,1,[4],[5],27⟩,
  ⟨9,8,9,0,1,[5],[4],27⟩,
  ⟨9,8,9,0,1,[6],[3],27⟩,
  ⟨9,8,9,0,1,[7],[2],27⟩,
  ⟨9,8,9,1,0,[2],[7],28⟩,
  ⟨9,8,9,1,0,[3],[6],27⟩,
  ⟨9,8,9,1,0,[4],[5],27⟩,
  ⟨9,8,9,1,0,[5],[4],27⟩,
  ⟨9,8,9,1,0,[6],[3],27⟩,
  ⟨9,8,9,1,0,[7],[2],27⟩,
  ⟨10,8,8,0,1,[3],[7],33⟩,
  ⟨10,8,8,0,1,[4],[6],33⟩,
  ⟨10,8,8,0,1,[5],[5],33⟩,
  ⟨10,8,8,0,1,[6],[4],33⟩,
  ⟨10,8,8,0,1,[7],[3],33⟩,
  ⟨11,7,7,0,0,[3, 3],[8, 8],36⟩,
  ⟨11,7,7,0,0,[3, 4],[7, 8],37⟩,
  ⟨11,7,7,0,0,[3, 5],[6, 8],37⟩,
  ⟨11,7,7,0,0,[3, 6],[5, 8],37⟩,
  ⟨11,7,7,0,0,[3, 7],[4, 8],37⟩,
  ⟨11,7,7,0,0,[3, 8],[3, 8],37⟩,
  ⟨11,7,7,0,0,[4, 4],[7, 7],36⟩,
  ⟨11,7,7,0,0,[4, 5],[6, 7],36⟩,
  ⟨11,7,7,0,0,[4, 6],[5, 7],36⟩,
  ⟨11,7,7,0,0,[4, 7],[4, 7],36⟩,
  ⟨11,7,7,0,0,[5, 5],[6, 6],36⟩,
  ⟨11,7,7,0,0,[5, 6],[5, 6],36⟩,
  ⟨12,7,7,0,1,[9],[9],47⟩
]

def Bands {α : Type} (s : Finset α) : Prop :=
  ∀ {A B C : Leg s}, Scene 12 A B C → ∀ w ∈ boxes,
    w.fits (B.home 12).card (A.home 12).card (C.home 12).card
      (A.inside (B.home 12) 12) (C.inside (B.home 12) 12)
      (A.vector (B.home 12) (spare 12 A B C)) (C.rev.vector (B.home 12) (spare 12 A B C)) = true →
    A.area (B.home 12) 12 + C.area (B.home 12) 12 ≤ w.price

def noFree : List (Nat × Nat × Nat) :=
  [(5,10,12), (6,9,12), (6,10,11), (7,8,12), (7,9,11), (7,10,10), (8,8,11), (8,9,10), (9,9,9)]

/-- Digits record the low use of each group on its preceding arc and
then on its following arc. The final three entries include charges. -/
structure Active where
  m : Nat
  a : Nat
  b : Nat
  c : Nat
  ae : Nat
  af : Nat
  be : Nat
  bf : Nat
  ce : Nat
  cf : Nat
  ga : Nat
  gb : Nat
  gc : Nat
  deriving DecidableEq, Repr

def active : List Active := [
  ⟨1,6,8,12,0,0,0,0,0,1,18,26,60⟩,
  ⟨1,6,8,12,0,0,0,0,1,0,18,26,60⟩,
  ⟨1,6,8,12,0,0,1,0,0,0,18,30,57⟩,
  ⟨1,7,7,12,0,0,0,0,0,1,22,22,60⟩,
  ⟨1,7,7,12,0,0,0,0,1,0,22,22,60⟩,
  ⟨1,7,7,12,0,0,1,0,0,0,22,25,58⟩,
  ⟨1,7,7,12,0,1,0,0,0,0,25,22,58⟩,
  ⟨2,5,8,12,0,0,0,0,0,0,19,34,66⟩,
  ⟨2,6,7,12,0,0,0,0,0,0,24,29,69⟩
]

end H30.Budget
