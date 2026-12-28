module

public import Sharp.Residents

@[expose] public section

/-! Exact decomposition of a gate, including arbitrary free/free swaps. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

namespace Leg
variable (D : Leg s)

theorem sum_by_push (Z : Finset α) (F : α → α → Nat → Prop) :
    (∑ z ∈ Z, D.mass (fun x y g => x=z ∧ F x y g)) =
      D.mass (fun x y g => x ∈ Z ∧ F x y g) := by
  simp only [D.mass_card]
  have h := sum_card_fiberwise_eq_card_filter (D.edges F) Z Prod.fst
  refine Eq.trans ?_ (Eq.trans h ?_)
  · apply sum_congr rfl
    intro z _
    apply congrArg Finset.card
    ext p
    simp only [D.mem_edges,mem_filter]
    exact ⟨fun ⟨t,e,b,f⟩ => ⟨⟨t,e,f⟩,b⟩,fun ⟨⟨t,e,f⟩,b⟩ => ⟨t,e,b,f⟩⟩
  · apply congrArg Finset.card
    ext p
    simp only [D.mem_edges,mem_filter]
    exact ⟨fun ⟨⟨t,e,f⟩,b⟩ => ⟨t,e,b,f⟩,fun ⟨t,e,b,f⟩ => ⟨⟨t,e,f⟩,b⟩⟩

theorem push_low (hz : z ∈ s) (out : z ∉ D.home r) :
    hit (D.rank 0 z < r) ≤ D.push z r := by
  by_cases l : D.rank 0 z < r
  · rw [hit_yes l]
    obtain ⟨t,b,c⟩ := D.leaves hz out
    obtain ⟨j,y,e,g⟩ := D.crossing l b c
    exact D.mass_pos.mpr ⟨j,z,y,e,rfl,g⟩
  · rw [hit_no l];omega

end Leg

def innerLow (r : Nat) (A B C : Leg s) :=
  A.inside (B.home r) r + C.inside (B.home r) r

def used (r : Nat) (A B C : Leg s) :=
  innerLow r A B C + innerLow r B C A + innerLow r C A B

namespace Scene
variable (P : Scene r A B C)
include P

theorem split_gate (lo : r ≤ k) :
    A.gate k = A.exits (B.home r) k + A.inside (B.home r) k + A.inside (C.home r) k +
      ∑ z ∈ spare r A B C, A.push z k := by
  unfold Leg.push
  rw [A.sum_by_push (spare r A B C) (fun _ _ g => g=k)]
  unfold Leg.gate Leg.count Leg.exits Leg.inside Leg.internal Leg.mass
  rw [← span.add (Nat.zero_le _),← span.add (Nat.zero_le _),← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  unfold Leg.depart
  by_cases h : ∃ x y, A.step t x y
  · obtain ⟨x,y,e⟩ := h
    simp only [A.atom_step e]
    by_cases g : A.rank t y = k
    · have a := (A.home_away e (lo.trans g.ge)).1
      have dom := (A.domain e.2.1).1
      by_cases b : x ∈ B.home r
      · have c := disjoint_left.mp P.rot.disj b
        by_cases d : y ∈ B.home r <;> simp [g,mem_spare,a,b,c,d,hit]
      · by_cases c : x ∈ C.home r
        · have d := P.from_left e c
          simp [g,mem_spare,a,b,c,d,hit]
        · simp [g,mem_spare,a,b,c,dom,hit]
    · simp [g,hit]
  · simp only [A.atom_idle h,Nat.add_zero]

theorem low_charge :
    r + A.inside (B.home r) r + A.inside (C.home r) r ≤
      A.gate r + (A.home r).card := by
  have eq := P.drop (k:=r) le_rfl (by omega)
  have h : A.front (spare r A B C) r 0 ≤ ∑ z ∈ spare r A B C, A.push z r := by
    rw [A.front_sum]
    exact Rows.sum_mono fun _ m =>
      A.push_low (mem_spare.mp m).1 (mem_spare.mp m).2.1
  rw [P.split_gate le_rfl];omega

theorem budget : r + (spare r A B C).card + used r A B C ≤ 14 := by
  have := P.low
  unfold total3 at this
  have := P.population
  have := P.low_charge
  have := P.rot.low_charge
  have := P.rot.rot.low_charge
  unfold used innerLow
  omega

theorem tight_exits (tight : r + (spare r A B C).card + used r A B C = 14) :
    A.front (spare r A B C) r 0 = ∑ z ∈ spare r A B C, A.push z r := by
  have h := P.low
  unfold total3 at h
  rw [P.split_gate le_rfl] at h
  have := P.population
  have := P.rot.low_charge
  have := P.rot.rot.low_charge
  have := P.drop (k:=r) le_rfl (by omega)
  apply le_antisymm
  · rw [A.front_sum]
    exact Rows.sum_mono fun _ m => A.push_low (mem_spare.mp m).1 (mem_spare.mp m).2.1
  · unfold used innerLow at tight
    omega

theorem tight_low (tight : r + (spare r A B C).card + used r A B C = 14) :
    total3 A B C r = 11 := by
  have h := P.low
  unfold total3 at h ⊢
  have := P.population
  have := P.low_charge
  have := P.rot.low_charge
  have := P.rot.rot.low_charge
  unfold used innerLow at tight
  omega

end Scene
end
end H30
