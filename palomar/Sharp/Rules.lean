module

public import Sharp.SortProfile
public import Sharp.Tight
public import Sharp.BudgetData

@[expose] public section

/-! Exact interface between three arcs and the priced column languages. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

open H30.Finite

def capOnBothSides (a b : Nat) (X Y : List Nat) (hs : List Hit) : Prop :=
  ∀ h ∈ hs, ∀ n,
    (if h.second then Y[h.g-h.i-b]? else X[h.g-h.i-a]?) = some n → h.i < n

def strictOnBothSides (hs : List Hit) : Prop :=
  ∀ (side : Bool) (d : Nat), let w := bandColumn d (faceScript side hs)
                           w = [] ∨ Rhythm w 1

variable {hs : List Hit} {a b : Nat} {X Y X' Y' : List Nat}

theorem Budget.within_get (le : Budget.within X Y = true) {i n : Nat} (hy : Y[i]? = some n) :
    ∃ j, X[i]? = some j ∧ j ≤ n := by
  induction X generalizing Y i with
  | nil => cases Y <;> simp_all [within]
  | cons u us ih =>
    cases Y with
    | nil => simp [within] at le
    | cons v vs =>
      simp only [within,Bool.and_eq_true,decide_eq_true_eq] at le
      cases i with
      | zero => simp at hy; simp [← hy,le.1]
      | succ i => exact ih le.2 hy

theorem capOnBothSides.mono (p : capOnBothSides a b X Y hs)
    (lx : Budget.within X X' = true) (ly : Budget.within Y Y' = true) :
    capOnBothSides a b X' Y' hs := by
  intro h m n hn
  cases e : h.second
  · simp only [e,Bool.false_eq_true,ite_false] at hn
    obtain ⟨j,hj,hb⟩ := Budget.within_get lx hn
    exact lt_of_lt_of_le (p h m j (by simp [e,hj])) hb
  · simp only [e,ite_true] at hn
    obtain ⟨j,hj,hb⟩ := Budget.within_get ly hn
    exact lt_of_lt_of_le (p h m j (by simp [e,hj])) hb

theorem SharpProfile.caps (p : SharpProfile A B C hs) :
    capOnBothSides (A.home 12).card (C.home 12).card
      (A.vector (B.home 12) (spare 12 A B C)) (C.rev.vector (B.home 12) (spare 12 A B C)) hs := by
  have sub : spare 12 A B C ⊆ s := sdiff_subset
  intro h mh n hn
  cases e : h.second
  · simp only [e,Bool.false_eq_true,ite_false] at hn
    have hi := (List.getElem?_eq_some_iff.mp hn).choose
    rw [Leg.vector_length] at hi
    obtain ⟨z,hz,hj⟩ := A.vector_index sub hi
    rw [← hj,A.vector_get _ hz sub] at hn
    cases hn
    exact p.cap_left h mh e z hz (by omega)
  · simp only [e,ite_true] at hn
    have hi := (List.getElem?_eq_some_iff.mp hn).choose
    rw [Leg.vector_length] at hi
    obtain ⟨z,hz,hj⟩ := C.rev.vector_index sub hi
    rw [← hj,C.rev.vector_get _ hz sub] at hn
    cases hn
    exact p.cap_right h mh e z hz (by omega)

theorem SharpProfile.strict (p : SharpProfile A B C hs) (P : Scene 12 A B C)
    (a : A.tight) (c : C.tight) : strictOnBothSides hs := by
  intro side d
  cases side
  · simp only [p.script_left]; exact (P.tight_group a c d).1
  · simp only [p.script_right]; exact (P.tight_group a c d).2

end
end H30
