module

public import Sharp.Mixed
public import Sharp.Tight

@[expose] public section

/-! Exact decomposition into two internal areas and a mixed counter suitable
for alignment. A free/free band exchange contributes one to this counter. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}


namespace Leg
variable (D : Leg s)

def mixedAt (U V : Finset α) (r : Nat) :=
  D.atom (fun x y g => wide r g ∧ ¬(x ∈ U ∧ y ∈ U) ∧ ¬(x ∈ V ∧ y ∈ V))

def mixed (U V : Finset α) (r : Nat) := span 0 D.len (D.mixedAt U V r)

theorem mixed_step (U V : Finset α) (r : Nat) (e : D.step t x y) :
    D.mixedAt U V r t =
      hit (wide r (D.rank t y) ∧ ¬(x ∈ U ∧ y ∈ U) ∧ ¬(x ∈ V ∧ y ∈ V)) := D.atom_step e _

theorem mixed_idle (U V : Finset α) (r : Nat) (off : ¬∃ x y, D.step t x y) :
    D.mixedAt U V r t = 0 := D.atom_idle off _

theorem mixed_volume {U V : Finset α} (disj : Disjoint U V) (r : Nat) :
    D.volume r = D.area U r + D.area V r + D.mixed U V r := by
  have eq : D.volume r = D.count (wide r) := by
    simpa only [volume,gate,count,true_and] using (D.wide_card r (fun _ _ => True)).symm
  rw [eq]
  unfold count area internal mass mixed mixedAt
  rw [← span.add (Nat.zero_le _),← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  by_cases h : ∃ x y, D.step t x y
  · obtain ⟨x,y,e⟩ := h
    simp only [D.atom_step e]
    by_cases a : x ∈ U ∧ y ∈ U
    · have b := disjoint_left.mp disj a.1
      simp [a.1,a.2,b,hit]
    · by_cases b : x ∈ V ∧ y ∈ V
      · have n := disjoint_left.mp disj.symm b.1
        simp [b.1,b.2,n,hit]
      · simp only [← and_assoc,a,b,false_and,not_false_eq_true,and_true,hit_no not_false,
          Nat.add_zero,Nat.zero_add]
  · simp only [D.atom_idle h,Nat.add_zero]

theorem mixed_reverse {U V : Finset α} (disj : Disjoint U V) (r : Nat) :
    D.rev.mixed V U r = D.mixed U V r := by
  have h := D.rev.mixed_volume disj.symm r
  rw [D.volume_rev,D.area_rev,D.area_rev,D.mixed_volume disj r] at h
  omega

end Leg

namespace Scene
variable (P : Scene r A B C)
include P

theorem mixed_volume :
    A.volume r = A.area (B.home r) r + A.area (C.home r) r +
      A.mixed (B.home r) (C.home r) r := A.mixed_volume P.rot.disj r

theorem mixed_bound :
    A.mixed (B.home r) (C.home r) r + (spare r A B C).card * (r+3-(A.home r).card) ≤
      3*(r+2-(A.home r).card) + Lengths.pairs (spare r A B C).card +
      A.charge (B.home r) (spare r A B C) (r+3-(A.home r).card) +
      A.rev.charge (C.home r) (spare r A B C) (r+3-(A.home r).card) +
      A.zz (spare r A B C) := by
  have := P.mixed_arc
  rw [P.mixed_volume] at this
  omega

end Scene
end
end H30
