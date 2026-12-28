module

public import Sharp.BudgetCost
public import Sharp.BudgetHints
public import Sharp.Row

@[expose] public section

/-! Suggested thresholds and box lookups are reductions to individually
proved inequalities. All arithmetic in these definitions is natural. -/
namespace H30.Budget

def trial (k a b e f : Nat) (x y : List Nat) (S T : Nat) : Nat :=
  if 3+f ≤ S ∧ 3+e ≤ T ∧ k+2+max e f ≤ S+T then
    Lengths.pairs k + bonus k (15-a) S x + bonus k (15-b) T y -
      Lengths.pairs (k-S) - Lengths.pairs (k-T)
  else Lengths.pairs k

def boxPrice (k a b e f : Nat) (x y : List Nat) (best : Nat) : List Box → Nat
  | [] => best
  | w::rest =>
    if w.fits k a b e f x y then min w.price (boxPrice k a b e f x y best rest)
    else boxPrice k a b e f x y best rest

def sided (k a b e f : Nat) (x y : List Nat) : Nat :=
  let h := hint k a x.length e f
  let first := trial k a b e f x y (h%16) (h/16%16)
  let both := if h/256%256 = 0 then first else
    min first (trial k a b e f x y (h/256%16) (h/4096%16))
  if 0 < x.length ∧ h/65536%2 = 1 then boxPrice k a b e f x y both boxes
  else both

def cap (k a b e f : Nat) (x : List Nat) : Nat :=
  sided k a b e f x (bar k x)

def pay (k a b e f : Nat) (x : List Nat) : Nat :=
  cap k a b e f x + charge x (15-a) + charge (bar k x) (15-b)

def estimate (k a m e f : Nat) : Nat := hint k a m e f / 131072

/-- Exactly the inequalities required of an actual pair of outward faces. -/
structure Valid (k a b e f : Nat) (x y : List Nat) (v : Nat) : Prop where
  pairs : v ≤ Lengths.pairs k
  row : ∀ S T, 3+f ≤ S → 3+e ≤ T → k+2+max e f ≤ S+T →
    v + Lengths.pairs (k-S) + Lengths.pairs (k-T) ≤
    Lengths.pairs k + bonus k (15-a) S x + bonus k (15-b) T y
  box : 0 < x.length → ∀ w ∈ boxes, w.fits k a b e f x y = true → v ≤ w.price

namespace Valid
variable {k a b e f v : Nat} {x y : List Nat}
variable (h : Valid k a b e f x y v)
include h

theorem trial_le (S T : Nat) : v ≤ trial k a b e f x y S T := by
  unfold trial
  split
  · rename_i p
    have := h.row S T p.1 p.2.1 p.2.2
    omega
  · exact h.pairs

theorem boxes_le {n : Nat} (u : v ≤ n) (m : 0 < x.length) (ws : List Box)
    (sub : ∀ w ∈ ws, w ∈ boxes) : v ≤ boxPrice k a b e f x y n ws := by
  induction ws with
  | nil => exact u
  | cons w ws ih =>
    have step := ih (fun t ht => sub t (List.mem_cons_of_mem _ ht))
    rw [boxPrice]
    split
    · rename_i fit
      exact le_min (h.box m w (sub w List.mem_cons_self) fit) step
    · exact step

theorem sided_le : v ≤ sided k a b e f x y := by
  unfold sided
  dsimp only
  have both : ∀ a₁ b₁ a₂ b₂ : Nat, ∀ p : Prop, ∀ inst : Decidable p,
      v ≤ @ite Nat p inst (trial k a b e f x y a₁ b₁)
        (min (trial k a b e f x y a₁ b₁) (trial k a b e f x y a₂ b₂)) := by
    intro a₁ b₁ a₂ b₂ p inst
    split
    · exact h.trial_le _ _
    · exact le_min (h.trial_le _ _) (h.trial_le _ _)
  split
  · rename_i p
    exact h.boxes_le (both _ _ _ _ _ _) p.1 boxes (fun _ m => m)
  · exact both _ _ _ _ _ _

end Valid
end H30.Budget

namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

namespace Scene
variable (P : Scene 12 A B C)
include P

private theorem group_pairs :
    A.area (B.home 12) 12 + C.area (B.home 12) 12 ≤ Lengths.pairs (B.home 12).card := by
  obtain ⟨M,N,h,k⟩ := P.toChain.assign (B.home 12)
  have one := card_le_card (h.covers_wide (wide 12))
  have two := card_le_card (k.covers_wide (wide 12))
  rw [← A.internal_card] at one
  rw [← C.rev.internal_card,C.internal_rev] at two
  rw [← h.total (B.home_sub 12)]
  exact Nat.add_le_add one two

theorem group_valid (boxes : 0 < (spare 12 A B C).card → Budget.Bands s) :
    Budget.Valid (B.home 12).card (A.home 12).card (C.home 12).card
      (A.inside (B.home 12) 12) (C.inside (B.home 12) 12)
      (A.vector (B.home 12) (spare 12 A B C)) (C.rev.vector (B.home 12) (spare 12 A B C))
      (A.area (B.home 12) 12 + C.area (B.home 12) 12) := by
  refine ⟨P.group_pairs,?_,?_⟩
  · intro S T hs ht hst
    have zs : spare 12 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
    have h := P.row_bound hs ht hst
    rw [A.bonus_vector _ zs,C.rev.bonus_vector _ zs] at h
    exact h
  · intro m
    rw [A.vector_length] at m
    exact boxes m P

theorem second_vector :
    C.rev.vector (B.home 12) (spare 12 A B C) =
    Budget.bar (B.home 12).card (A.vector (B.home 12) (spare 12 A B C)) :=
  P.ca.vector_bar (B.home_sub 12) (fun _ m => (mem_spare.mp m).1)
    (disjoint_left.mpr fun _ u z => (mem_spare.mp z).2.2.1 u)

theorem internal_cap (boxes : 0 < (spare 12 A B C).card → Budget.Bands s) :
    A.area (B.home 12) 12 + C.area (B.home 12) 12 ≤
      Budget.cap (B.home 12).card (A.home 12).card (C.home 12).card
        (A.inside (B.home 12) 12) (C.inside (B.home 12) 12)
        (A.vector (B.home 12) (spare 12 A B C)) := by
  rw [Budget.cap,← P.second_vector]
  exact (P.group_valid boxes).sided_le

theorem earned_pay (boxes : 0 < (spare 12 A B C).card → Budget.Bands s) :
    earned 12 A B C ≤
      Budget.pay (B.home 12).card (A.home 12).card (C.home 12).card
        (A.inside (B.home 12) 12) (C.inside (B.home 12) 12)
        (A.vector (B.home 12) (spare 12 A B C)) := by
  have zs : spare 12 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  rw [earned,Budget.pay,A.charge_vector _ zs,C.rev.charge_vector _ zs,P.second_vector]
  exact Nat.add_le_add_right (Nat.add_le_add_right (P.internal_cap boxes) _) _

end Scene
end
end H30
