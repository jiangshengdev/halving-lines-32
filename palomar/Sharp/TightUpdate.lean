module

public import Sharp.TightColumn

@[expose] public section

/-! Transitions of the per-column monitor. Only a center can drop the
prefix count. A neighbor in the group has both central slots in the
group on either side, using the preceding lock or the next center. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

variable {U : Finset α} {d q : Nat}

namespace Leg
variable (D : Leg s)

theorem monitor_mid (o : Outward D U) (sub : U ⊆ s) (disj : Disjoint (D.home 12) U)
    (h : D.Monitor U d t q) (e : D.step t x y) (g : D.rank t y = 14) :
    ∃ q', D.Monitor U d (t+1) q' := by
  have e1 := D.exchange e
  have past := D.unlocked e g
  have next := D.locks e g
  have w : wide 12 (D.rank t y) := by unfold wide;omega
  have recd := D.record_step o sub disj e w d
  have left : D.holds U 13 t ↔ x ∈ U := D.at_slot sub (D.domain e.2.1).1 (by omega)
  have right : D.holds U 14 t ↔ y ∈ U := D.at_slot sub (D.domain e.2.1).2 g
  have left' : D.holds U 13 (t+1) ↔ y ∈ U := D.at_slot sub (D.domain e.2.1).2 (by omega)
  have flow := o.flow 14 e.1
  unfold depart at flow
  rw [D.atom_step e] at flow
  by_cases hy : y ∈ U
  · have f : D.front U 14 (t+1) = D.front U 14 t := by
      rw [hit_no (fun h => h.2.1 hy),Nat.add_zero] at flow
      exact flow.symm
    by_cases act : d + D.front U 14 t = 14
    · have ne : q ≠ 1 := fun a => ((h.center a act).2.resolve_left past) (right.mpr hy)
      rw [ite_eq_left ⟨hy,act⟩,g] at recd
      refine ⟨1,⟨?_,by omega,fun _ _ => ⟨left'.mpr hy,.inl next⟩,
        fun a => (Nat.ne_of_lt (by decide : 1 < 2) a).elim, fun _ _ _ => rfl⟩⟩
      rw [recd]
      exact h.valid.center ne
    · rw [ite_eq_right (fun p => act p.2),List.append_nil] at recd
      exact ⟨q,D.monitor_inactive h act f recd⟩
  · rw [ite_eq_right (fun p => hy p.1),List.append_nil] at recd
    have weak : D.front U 14 (t+1) ≤ D.front U 14 t := by omega
    refine ⟨q,⟨recd.symm ▸ h.valid,fun a => h.early (a.trans_le (Nat.add_le_add_left weak _)),
      ?_,?_,fun _ _ a => (hy (left'.mp a)).elim⟩⟩
    · intro center active
      have old : d + D.front U 14 t = 14 := by
        by_contra ne
        have := h.early (by omega)
        omega
      have hx := left.mp (h.center center old).1
      rw [hit_yes ⟨hx,hy,g⟩] at flow
      omega
    · exact fun side => (hy (right.mp (h.side side).2.2)).elim

theorem monitor_side (bound : D.tight) (o : Outward D U) (sub : U ⊆ s)
    (disj : Disjoint (D.home 12) U) (h : D.Monitor U d t q)
    (e : D.step t x y) (g : near (D.rank t y)) : ∃ q', D.Monitor U d (t+1) q' := by
  obtain ⟨past,next⟩ := D.tight_neighbor bound e g
  have w : wide 12 (D.rank t y) := by unfold near at g;unfold wide;omega
  have f := D.near_front e (by unfold near at g;omega) U
  have recd := D.record_step o sub disj e w d
  by_cases act : d + D.front U 14 t = 14
  · have e1 := D.exchange e
    by_cases hy : y ∈ U
    · rw [ite_eq_left ⟨hy,act⟩] at recd
      have slots : D.holds U 13 t ∧ D.holds U 14 (t+1) := by
        rcases g with l|r
        · have a : D.holds U 13 t := ⟨y,hy,l⟩
          exact ⟨a,(D.near_slot e (by omega) (by omega)).mpr (D.tight_left o sub past a)⟩
        · have b : D.holds U 14 (t+1) := ⟨y,hy,by omega⟩
          exact ⟨(D.near_slot e (by omega) (by omega)).mp
            (D.tight_right bound o sub e.1 next b),b⟩
      obtain rfl := h.ready act past slots.1
      refine ⟨2,⟨?_,by omega,by omega,fun _ => ⟨by omega,next,slots.2⟩,
        fun _ a => (next a).elim⟩⟩
      rw [recd]
      exact h.valid.side g
    · rw [ite_eq_right (fun p => hy p.1),List.append_nil] at recd
      refine ⟨q,⟨recd.symm ▸ h.valid,by omega,?_,fun side => ((h.side side).2.1 past).elim,
        fun _ a => (next a).elim⟩⟩
      intro center _
      have a := (h.center center act).1
      rcases g with l|r
      · exact (hy ((D.at_slot sub (D.domain e.2.1).2 l).mp a)).elim
      · have left := (D.near_slot (k:=13) e (by omega) (by omega)).mpr a
        have right : D.holds U 14 (t+1) ↔ y ∈ U := D.at_slot sub (D.domain e.2.1).2 (by omega)
        exact ⟨left,.inr (fun b => hy (right.mp b))⟩
  · rw [ite_eq_right (fun p => act p.2),List.append_nil] at recd
    exact ⟨q,D.monitor_inactive h act f recd⟩

end Leg
end
end H30
