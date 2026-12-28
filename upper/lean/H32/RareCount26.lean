module
public import H32.OneShape26
public import H32.Scalar26
public import H32.Project26
@[expose] public section

/-! With a depth clipped at 14, an actual gate 15 can acquire extra
preimages. This only increases the projected four-gate count. Gate 11
is exact in both directions. -/
namespace H30
noncomputable section
open Finset Chip Rate26
open scoped Classical
variable {α : Type} {s U : Finset α} {t : Nat} {x y : α}

namespace Leg
variable (D : Leg s) (F : Plan26) (sd : Bool)
theorem phys_quad26 (sub : U ⊆ s) (disj : Disjoint (D.home 11) U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (live : quad 11 (D.rank t y)) : hot (D.tag26 U sd F t y) = true := by
  apply decide_eq_true
  rw [D.tag26_depth]
  let X := D.others 11 U
  have xs := D.others_sub 11 U
  have ys := sub hy
  have pos := D.prior_lt hx e.2.1
  have full : (D.home 11).card + D.front U (D.rank t y) t +
      D.front X (D.rank t y) t = D.rank t y := by
    have dis : Disjoint (D.home 11 ∪ U) X := disjoint_sdiff_self_right
    rw [← D.home_low e.1.le (show 11 ≤ D.rank t y by unfold quad at live;omega),
      ← D.front_union disj,← D.front_union dis]
    unfold X others
    rw [union_sdiff_of_subset (union_subset (D.home_sub 11) sub),D.full _ (D.rank_bound ys t).le]
  change 12 ≤ D.depth 11 U t y + D.prior U t y ∧ D.depth 11 U t y + D.prior U t y ≤ 15
  unfold X at full
  rw [← D.prior_eq sub ys,← D.prior_eq xs ys] at full
  unfold Leg.depth
  unfold quad at live
  omega

theorem tag_quad26 (sub : U ⊆ s) (disj : Disjoint (D.home 11) U) :
    let xs := D.copyAt U (D.tag26 U sd F) D.len
    D.quadArea U 11 ≤ xs.countP hot ∧ xs.countP Rate26.low = D.inside U 11 := by
  dsimp only
  constructor
  · let E := D.tag26 U sd F
    let P := fun (x y : α) (g : Nat) => x ∈ U ∧ y ∈ U ∧ quad 11 g
    refine along (Nat.zero_le D.len)
      (fun t => span 0 t (D.atom P) ≤ (D.copyAt U E t).countP hot)
      (by rw [span.same];exact Nat.zero_le _) ?_
    intro t _ _ ih
    rw [span.succ (Nat.zero_le _)]
    by_cases picked : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U
    · obtain ⟨x,y,e,hx,hy⟩ := picked
      rw [D.copy_step E e hx hy,List.countP_append,D.atom_step e]
      apply Nat.add_le_add ih
      by_cases q : quad 11 (D.rank t y)
      · have h := D.phys_quad26 F sd sub disj e hx hy q
        simp [P,hx,hy,q,hit,E,h]
      · simp [P,q,hit]
    · have off : D.atom P t = 0 := hit_no fun ⟨x,y,e,m,n,_⟩ => picked ⟨x,y,e,m,n⟩
      rwa [D.copy_idle E picked,off,Nat.add_zero]
  · apply D.copy_count
    intro t x y e hx hy
    rw [Rate26.low,decide_eq_true_iff,D.tag26_depth]
    exact (D.depth_agree (r:=11) (g:=11) sub disj e hx hy le_rfl (by decide)).symm

theorem silent_low26 (U : Finset α) :
    (D.copyAt U (D.silent26 U) D.len).countP Rate26.low = 0 := by
  refine along (Nat.zero_le D.len)
    (fun t => (D.copyAt U (D.silent26 U) t).countP Rate26.low = 0) rfl ?_
  intro t _ _ ih
  by_cases picked : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U
  · obtain ⟨x,y,e,hx,hy⟩ := picked
    have no : ¬Rate26.low (D.silent26 U t y) := by
      simp only [Rate26.low,silent26,Chip.depth,show ¬15<15 by decide,ite_false,decide_eq_true_eq]
      omega
    rw [D.copy_step _ e hx hy]
    simp [List.countP_append,no,ih]
  · rwa [D.copy_idle _ picked]
end Leg
end
end H30
