module

-- Adapted from jiangshengdev/halving-lines-28 (4fa7f19), H28/Finite/Model.lean by src/derive.py
public import Std

@[expose] public section

/-!
A two-sided projection, in the order of §4 of the handoff.
Labels are zero-based. Gates and local indices are one-based.
An event has a side, a physical gate, and a local gate.
-/
set_option autoImplicit false
namespace H30.Finite

structure Hit where
  second : Bool
  g : Nat
  i : Nat
  deriving DecidableEq, Repr

structure Col where
  second : Bool
  shift : Nat
  cap : Nat
  low : Nat
  deriving DecidableEq, Repr

def Col.event (c : Col) (i : Nat) : Hit := ⟨c.second, c.shift+i, i⟩

def Col.allows (c : Col) (i : Nat) : Bool :=
  decide (0 < i ∧ i < c.cap ∧ c.low < c.shift+i)

def side (k a cap low : Nat) (s : Bool) : List Col :=
  (List.range (18-a)).map fun e => ⟨s, a+e, if e = 0 then cap else k, low⟩

/-- `none` means no free label. Low = 12 forbids the small gates. -/
def columns (k a b : Nat) (p : Option Nat) (low : Nat) : List Col :=
  side k a (p.elim k (k-·)) low false ++ (side k b (p.getD k) low true).reverse

/-- Adjacent increasing exchange at the one-based local gate i. -/
inductive Asc : List Nat → Nat → List Nat → Prop where
  | mk (l r : List Nat) {x y : Nat} (lt : x < y) :
      Asc (l ++ x :: y :: r) (l.length + 1) (l ++ y :: x :: r)

theorem Asc.perm {v w : List Nat} {i : Nat} (h : Asc v i w) : v.Perm w := by
  cases h
  exact List.Perm.append_left _ (.swap ..)

theorem Asc.range {v w : List Nat} {i : Nat} (h : Asc v i w) :
    0 < i ∧ i < v.length := by
  cases h
  simp only [List.length_append,List.length_cons]
  omega

/-- Any number of exchanges is permitted in each column, including none. -/
inductive Walk : List Col → List Nat → List Nat → List Hit → Prop where
  | stop (v : List Nat) : Walk [] v v []
  | skip {cs c v w hs} (next : Walk cs v w hs) : Walk (c::cs) v w hs
  | take {cs c v u w hs i} (swap : Asc v i u) (legal : Col.allows c i = true)
      (next : Walk (c::cs) u w hs) : Walk (c::cs) v w (c.event i :: hs)

def Projection (k a b : Nat) (p : Option Nat) (low : Nat) (hs : List Hit) : Prop :=
  Walk (columns k a b p low) (List.range k) (List.range k).reverse hs

def Hit.three (h : Hit) : Bool := decide (13 ≤ h.g ∧ h.g ≤ 15)
def three (hs : List Hit) : Nat := hs.countP Hit.three
def mid (hs : List Hit) : Nat := hs.countP (fun h => h.g == 14)

def Avoid (a : Nat) (l r : List Hit) : Prop :=
  ∀ h ∈ l, ∀ j ∈ r, h.second = false → j.second = true →
    13 ≤ h.g → h.g ≤ 15 → h.g = j.g → a+h.i+j.i ≠ h.g

end H30.Finite
