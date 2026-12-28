module

public import Sharp.Split

@[expose] public section

/-! Shared notation for a group resident on B. Its two outward arcs are A and C.rev. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

def wide (r g : Nat) := r+1 ≤ g ∧ g ≤ r+3

namespace Leg
variable (D : Leg s)

def area (U : Finset α) (r : Nat) := D.internal U (wide r)
def volume (r : Nat) := D.gate (r+1) + D.gate (r+2) + D.gate (r+3)
def charge (U Z : Finset α) (d : Nat) :=
  ∑ z ∈ Z, min (D.prior U 0 z) (d-D.prior Z 0 z)
def rowBonus (U Z : Finset α) (d S : Nat) :=
  ∑ j ∈ range U.card, (min j (d-Z.card+(Z.filter fun z => j < D.prior U 0 z).card) - S)

@[simp] theorem area_rev (U : Finset α) (r : Nat) : D.rev.area U r = D.area U r :=
  D.internal_rev _ _
@[simp] theorem volume_rev (r : Nat) : D.rev.volume r = D.volume r := by
  simp only [volume,Leg.gate_rev]

theorem wide_card (r : Nat) (P : α → α → Prop) :
    D.mass (fun x y g => P x y ∧ wide r g) =
      D.mass (fun x y g => P x y ∧ g=r+1) + D.mass (fun x y g => P x y ∧ g=r+2) +
        D.mass (fun x y g => P x y ∧ g=r+3) := by
  unfold mass
  rw [← span.add (Nat.zero_le _),← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  by_cases h : ∃ x y, D.step t x y
  · obtain ⟨x,y,e⟩ := h
    simp only [D.atom_step e]
    by_cases p : P x y
    · simp only [p,true_and,wide,hit]
      split <;> split <;> split <;> split <;> omega
    · simp [p,hit]
  · simp only [D.atom_idle h,Nat.add_zero]

theorem area_eq (U : Finset α) (r : Nat) : D.area U r =
    D.inside U (r+1) + D.inside U (r+2) + D.inside U (r+3) := by
  simpa only [area,inside,internal,and_assoc] using D.wide_card r (fun x y => x ∈ U ∧ y ∈ U)
end Leg

def earned (r : Nat) (A B C : Leg s) :=
  A.area (B.home r) r + C.area (B.home r) r +
  A.charge (B.home r) (spare r A B C) (r+3-(A.home r).card) +
  C.rev.charge (B.home r) (spare r A B C) (r+3-(C.home r).card)

theorem Scene.few (P : Scene r A B C) : (spare r A B C).card ≤ 2 := by
  have := P.budget
  have := P.sizes
  omega

end
end H30
