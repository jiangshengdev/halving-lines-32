module

public import Sharp.BudgetData

@[expose] public section

/-! Computable versions of both finite sums, with a change of variables
from the free labels to their ordinal indices. -/
namespace H30.Budget
open Finset

def scan (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => scan f n + f n

theorem scan_eq (f : Nat → Nat) (n : Nat) : scan f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan, ih, sum_range_succ]

def charge (x : List Nat) (d : Nat) :=
  scan (fun i => min ((x[i]?).getD 0) (d-i)) x.length

def after (x : List Nat) (j : Nat) := x.countP (fun v => decide (j < v))

def bonus (k d S : Nat) (x : List Nat) :=
  scan (fun j => if j ≤ S then 0 else min j (d-x.length+after x j) - S) k

private theorem counts (idx : List Nat) (f : Nat → Nat) (j : Nat) :
    after (idx.map f) j = (idx.map (fun i => hit (j < f i))).sum := by
  induction idx with
  | nil => simp [after]
  | cons a l ih =>
    unfold after at *
    rw [List.map_cons,List.countP_cons,List.map_cons,List.sum_cons,ih,Nat.add_comm]
    simp [hit]

theorem after_range (n j : Nat) (f : Nat → Nat) :
    after ((List.range n).map f) j = ∑ i ∈ range n, hit (j < f i) := by
  rw [counts,← List.sum_toFinset _ List.nodup_range]
  have h : (List.range n).toFinset = range n := by ext; simp
  rw [h]

end H30.Budget

namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

namespace Leg
variable (D : Leg s) {U Z : Finset α}

theorem charge_vector (U : Finset α) (zs : Z ⊆ s) (d : Nat) :
    D.charge U Z d = Budget.charge (D.vector U Z) d := by
  unfold charge Budget.charge
  rw [Budget.scan_eq,D.vector_length,← D.prior_image zs 0,sum_image (D.prior_inj zs 0)]
  exact sum_congr rfl fun z hz => by rw [D.vector_get U hz zs]; rfl

theorem after_vector (U : Finset α) (zs : Z ⊆ s) (j : Nat) :
    Budget.after (D.vector U Z) j = (Z.filter fun z => j < D.prior U 0 z).card := by
  rw [vector,Budget.after_range,← D.prior_image zs 0,sum_image (D.prior_inj zs 0),
      ← sum_hit]
  exact sum_congr rfl fun z hz => by rw [D.vectorAt_eq U hz zs]

theorem bonus_vector (U : Finset α) (zs : Z ⊆ s) (d S : Nat) :
    D.rowBonus U Z d S = Budget.bonus U.card d S (D.vector U Z) := by
  unfold rowBonus Budget.bonus
  rw [Budget.scan_eq]
  apply sum_congr rfl
  intro j _
  rw [D.vector_length,D.after_vector U zs]
  split <;> omega

end Leg
end
end H30
