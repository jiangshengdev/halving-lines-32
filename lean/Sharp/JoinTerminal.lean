module

public import Sharp.Rules
public import Sharp.BudgetCap

@[expose] public section

/-!
The last-group projections. Three additional rectangles and two penalized
rectangles are separate obligations. The first row of extras.txt is written
here with its sides exchanged to match the orientation of the 12-group.
-/
namespace H30
open H30.Finite

namespace Budget.Box

def Sound (w : Box) : Prop :=
  ∀ {hs : List Hit}, Projection w.k w.a w.b none 0 hs →
    capOnBothSides w.a w.b w.X w.Y hs →
    faceLow false hs = w.e → faceLow true hs = w.f → three hs ≤ w.price

theorem from_direct {w : Box} {k a b e f : Nat} {x y : List Nat} {hs : List Hit}
    (good : w.Sound) (fits : w.direct k a b e f x y = true)
    (path : Projection k a b none 0 hs) (positions : capOnBothSides a b x y hs)
    (left : faceLow false hs = e) (right : faceLow true hs = f) :
    three hs ≤ w.price := by
  simp only [direct,Bool.and_eq_true,beq_iff_eq] at fits
  rcases fits with ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,lx⟩,ly⟩
  exact good path (positions.mono lx ly) left right

end Budget.Box

namespace Join

def extras : List Budget.Box := [
  ⟨12,7,6,0,0,[7,9],[5,8],44⟩,
  ⟨12,7,6,0,0,[4,6],[9,9],43⟩,
  ⟨12,7,6,0,0,[9,9],[4,4],44⟩
]

structure Weighted where
  k : Nat
  a : Nat
  b : Nat
  X : List Nat
  Y : List Nat
  u : Nat
  v : Nat
  price : Nat
  deriving Repr, DecidableEq

def weights : List Weighted := [
  ⟨12,7,6,[4,12],[5,12],8,9,42⟩,
  ⟨12,8,5,[3,10],[5,10],7,10,41⟩
]

def Weighted.adjusted (w : Weighted) (x y : List Nat) :=
  w.price + ((x[1]?).getD 0 - w.u) + ((y[1]?).getD 0 - w.v)

def Weighted.Sound (w : Weighted) : Prop :=
  ∀ {hs : List Hit} {x y : List Nat}, Projection w.k w.a w.b none 0 hs →
    capOnBothSides w.a w.b x y hs → Budget.within x w.X = true → Budget.within y w.Y = true →
    faceLow false hs = 0 → faceLow true hs = 0 → strictOnBothSides hs →
    three hs ≤ w.adjusted x y

def Weighted.fits (w : Weighted) (k a b e f : Nat) (x y : List Nat) : Bool :=
  w.k == k && w.a == a && w.b == b && e == 0 && f == 0 &&
    Budget.within x w.X && Budget.within y w.Y

def terminalOK : Prop := (∀ w ∈ extras, w.Sound) ∧ ∀ w ∈ weights, w.Sound

def directPrice (k a b e f : Nat) (x y : List Nat) (n : Nat) : List Budget.Box → Nat
  | [] => n
  | w::l =>
    let z := directPrice k a b e f x y n l
    if w.direct k a b e f x y then min w.price z else z

def penalized (k a b e f : Nat) (x y : List Nat) (n : Nat) : List Weighted → Nat
  | [] => n
  | w::l =>
    let z := penalized k a b e f x y n l
    if w.fits k a b e f x y then min (w.adjusted x y) z else z

def finish (k a b e f : Nat) (x : List Nat) :=
  let y := Budget.bar k x
  let n := Budget.cap k a b e f x
  penalized k a b e f x y (directPrice k a b e f x y n extras) weights

variable {k a b e f n : Nat} {x y : List Nat} {hs : List Hit}

theorem direct_le (l : List Budget.Box) (good : ∀ w ∈ l, w.Sound)
    (path : Projection k a b none 0 hs) (positions : capOnBothSides a b x y hs)
    (left : faceLow false hs = e) (right : faceLow true hs = f) (hi : three hs ≤ n) :
    three hs ≤ directPrice k a b e f x y n l := by
  induction l with
  | nil => exact hi
  | cons w l ih =>
    have tail := ih (fun p hp => good p (List.mem_cons_of_mem _ hp))
    rw [directPrice]
    split
    · rename_i fits
      exact le_min (Budget.Box.from_direct (good w List.mem_cons_self) fits
        path positions left right) tail
    · exact tail

theorem weighted_le (l : List Weighted) (good : ∀ w ∈ l, w.Sound)
    (path : Projection k a b none 0 hs) (positions : capOnBothSides a b x y hs)
    (left : faceLow false hs = e) (right : faceLow true hs = f)
    (strict : strictOnBothSides hs) (hi : three hs ≤ n) :
    three hs ≤ penalized k a b e f x y n l := by
  induction l with
  | nil => exact hi
  | cons w l ih =>
    have tail := ih (fun p hp => good p (List.mem_cons_of_mem _ hp))
    rw [penalized]
    split
    · rename_i fits
      simp only [Weighted.fits,Bool.and_eq_true,beq_iff_eq] at fits
      rcases fits with ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,lx⟩,ly⟩
      exact le_min (good w List.mem_cons_self path positions lx ly left right strict) tail
    · exact tail

theorem finish_le (good : terminalOK) (path : Projection k a b none 0 hs)
    (positions : capOnBothSides a b x (Budget.bar k x) hs)
    (left : faceLow false hs = e) (right : faceLow true hs = f)
    (strict : strictOnBothSides hs) (hi : three hs ≤ Budget.cap k a b e f x) :
    three hs ≤ finish k a b e f x :=
  weighted_le weights good.2 path positions left right strict
    (direct_le extras good.1 path positions left right hi)

end Join
end H30
