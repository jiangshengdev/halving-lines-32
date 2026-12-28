module

public import Sharp.TightUpdate

@[expose] public section

/-! In a tight leg, every occupied column of the internal chronological
band record starts and ends with 14, with exactly one 13 or 15 between
successive centers. This remains true when the record is read backwards. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

variable {U : Finset α}

namespace Leg
variable (D : Leg s)

theorem monitor_prefix (bound : D.tight) (o : Outward D U) (sub : U ⊆ s)
    (disj : Disjoint (D.home 12) U) (d : Nat) (ht : t ≤ D.len) :
    ∃ q, D.Monitor U d t q := by
  refine along (Nat.zero_le t) (fun j => ∃ q, D.Monitor U d j q)
    ⟨0,D.monitor_start U d⟩ ?_
  rintro j _ lt ⟨q,h⟩
  by_cases on : ∃ x y, D.step j x y ∧ wide 12 (D.rank j y)
  · obtain ⟨x,y,e,w⟩ := on
    by_cases g : D.rank j y = 14
    · exact D.monitor_mid o sub disj h e g
    · exact D.monitor_side bound o sub disj h e (by unfold wide at w;unfold near;omega)
  · exact ⟨q,D.monitor_quiet bound (lt.trans_le ht) (fun x y e g => on ⟨x,y,e,g⟩) h⟩

theorem tight_column (bound : D.tight) (o : Outward D U) (sub : U ⊆ s)
    (disj : Disjoint (D.home 12) U) (d : Nat) :
    bandColumn d (D.trail U 12 D.len) = [] ∨ Rhythm (bandColumn d (D.trail U 12 D.len)) 1 := by
  obtain ⟨q,h⟩ := D.monitor_prefix bound o sub disj d le_rfl
  have a : q ≠ 2 := fun side => (h.side side).2.1 (D.lock_end bound)
  have b := h.valid.range
  have c : q=0 ∨ q=1 := by omega
  rcases c with rfl|rfl
  · exact .inl h.valid.empty
  · exact .inr h.valid

theorem tight_column_back (bound : D.tight) (o : Outward D U) (sub : U ⊆ s)
    (disj : Disjoint (D.home 12) U) (d : Nat) :
    bandColumn d (D.trail U 12 D.len).reverse = [] ∨
      Rhythm (bandColumn d (D.trail U 12 D.len).reverse) 1 := by
  rw [bandColumn_reverse]
  rcases D.tight_column bound o sub disj d with eq|h
  · exact .inl (by rw [eq]; rfl)
  · exact .inr h.reverse

end Leg

theorem Scene.tight_group (P : Scene 12 A B C)
    (ha : A.tight) (hc : C.tight) (d : Nat) :
    (bandColumn d (A.trail (B.home 12) 12 A.len) = [] ∨
      Rhythm (bandColumn d (A.trail (B.home 12) 12 A.len)) 1) ∧
    (bandColumn d (C.trail (B.home 12) 12 C.len) = [] ∨
      Rhythm (bandColumn d (C.trail (B.home 12) 12 C.len)) 1) := by
  refine ⟨A.tight_column ha P.right (B.home_sub _) P.disj d,?_⟩
  have h := C.rev.tight_column_back (C.tight_rev.mpr hc) P.rot.rot.left (B.home_sub _)
    P.rot.disj.symm d
  rw [C.reverse_trail,List.reverse_reverse] at h
  exact h

end
end H30
