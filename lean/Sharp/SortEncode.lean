module

public import Sharp.SortStable

@[expose] public section

/-! The active column labels and the exact count and trace guarantees used
when joining the three legs. The unscored middle leg uses the original
H30.Leg.silent annotation. -/
namespace H30
noncomputable section
open Finset H30.Finite
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s}
variable {r g t u k : Nat} {x y z v w : α}

open Transfer

def sortSafe (h j : Hit) : Prop :=
  independent h j ∧ (h.three = true → j.three = true → key h ≤ key j)

theorem sortSafe.of_order {h j : Hit} (ok : key h ≤ key j) : sortSafe h j :=
  ⟨fun q => (not_lt.mpr ok q).elim,fun _ _ => ok⟩

namespace Leg
variable (D : Leg s) {side : Bool}

def stamped (U : Finset α) (side : Bool) (t : Nat) (y : α) : Hit :=
  ⟨side,D.depth 12 U t y + D.prior U t y,D.prior U t y⟩

theorem stamp_key : key (D.stamped U side t y) =
    if side then 31-D.depth 12 U t y else D.depth 12 U t y := by
  simp only [key,stamped,Nat.add_sub_cancel]

theorem stamp_flip (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    D.rev.stamped U side (D.len-1-t) x = D.stamped U side t y := by
  unfold stamped
  rw [D.flip_depth e hx hy,(D.rev_offset e hx hy).2]

theorem stamp_agree (sub : U ⊆ s) (disj : Disjoint (D.home 12) U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (lo : 12 ≤ g) (hi : g ≤ 15) :
    (D.stamped U side t y).g = g ↔ D.rank t y = g :=
  (D.depth_agree sub disj e hx hy lo hi).symm

theorem stamp_band (sub : U ⊆ s) (disj : Disjoint (D.home 12) U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    (D.stamped U side t y).three = true ↔ wide 12 (D.rank t y) := by
  rw [hit_three_eq]
  constructor
  · intro h
    have a := (D.stamp_agree (side:=side) sub disj e hx hy
      (by have := h.1;omega) h.2).mp rfl
    rwa [a]
  · intro h
    have a := (D.stamp_agree (side:=side) sub disj e hx hy
      (by have := h.1;omega) h.2).mpr rfl
    rwa [a]

theorem depth_order (sub : U ⊆ s) (disj : Disjoint (D.home 12) U) (o : Outward D U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (f : D.step u v w) (hv : v ∈ U) (hw : w ∈ U) (tu : t < u)
    (a : (D.stamped U side t y).three = true) (b : (D.stamped U side u w).three = true) :
    D.depth 12 U t y ≤ D.depth 12 U u w := by
  have := D.depth_band sub disj e hx hy ((D.stamp_band sub disj e hx hy).mp a)
  have := D.depth_band sub disj f hv hw ((D.stamp_band sub disj f hv hw).mp b)
  have := o.monotone (12+2) tu.le f.1.le
  omega

theorem stamp_left (sub : U ⊆ s) (disj : Disjoint (D.home 12) U) (o : Outward D U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (f : D.step u v w) (hv : v ∈ U) (hw : w ∈ U) (tu : t < u) :
    sortSafe (D.stamped U false t y) (D.stamped U false u w) := by
  simp only [sortSafe,independent,D.stamp_key,Bool.false_eq_true,ite_false]
  exact ⟨fun inv => .inr (D.depth_gap o e hx f hw tu inv),
    D.depth_order sub disj o e hx hy f hv hw tu⟩

theorem stamp_right (sub : U ⊆ s) (disj : Disjoint (D.home 12) U) (o : Outward D.rev U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (f : D.step u v w) (hv : v ∈ U) (hw : w ∈ U) (tu : t < u) :
    sortSafe (D.stamped U true t y) (D.stamped U true u w) := by
  have ut := f.1
  rw [← D.stamp_flip e hx hy,← D.stamp_flip f hv hw]
  simp only [sortSafe,independent,stamp_key,ite_true]
  have lt : D.len-1-u < D.len-1-t := by omega
  refine ⟨fun inv => .inl (D.rev.depth_gap (r:=12) o (D.back_step f) hw (D.back_step e) hx lt ?_),?_⟩
  · omega
  · intro a b
    have := D.rev.depth_order sub disj o (D.back_step f) hw hv (D.back_step e) hy hx lt b a
    omega

structure Stamped (U : Finset α) (side : Bool) (hs : List Hit) : Prop where
  center : mid hs = D.inside U 14
  area : three hs = D.area U 12
  low : faceLow side hs = D.inside U 12
  other : ∀ d, d ≠ side → faceLow d hs = 0
  script : faceScript side hs = D.trail U 12 D.len
  blank : ∀ d, d ≠ side → faceScript d hs = []
  every : ∀ h ∈ hs, D.produced U (D.stamped U side) h

theorem tag_ok (sub : U ⊆ s) (disj : Disjoint (D.home 12) U)
    {lab : α → Nat} {hs : List Hit}
    (log : D.Written U lab (D.stamped U side) sortSafe D.len hs)
    (eq : hs = D.copyAt U (D.stamped U side) D.len) :
    D.Stamped U side hs := by
  subst hs
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ m => log.origin m⟩
  · rw [log.count]
    exact D.tally_eq _ _ fun e hx hy =>
      D.stamp_agree sub disj e hx hy (by decide) (by decide)
  · exact D.copy_count _ _ _ (wide 12) fun e hx hy => D.stamp_band sub disj e hx hy
  · apply D.copy_count _ _ _ (fun g => g = 12)
    intro t x y e hx hy
    rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq,and_iff_right (show
      (D.stamped U side t y).second = side from rfl)]
    exact D.stamp_agree sub disj e hx hy le_rfl (by decide)
  · intro d ne
    apply D.copy_zero
    intro t x y _ _ _
    simp [stamped,Ne.symm ne]
  · apply D.copy_script
    intro t x y e hx hy
    rw [D.stamp_band sub disj e hx hy,and_iff_left (show
      (D.stamped U side t y).second = side from rfl)]
    exact ⟨Iff.rfl,fun h => ⟨(D.stamp_agree sub disj e hx hy (by have := h.1;omega)
      h.2).mpr rfl,rfl⟩⟩
  · intro d ne
    exact D.copy_no_script (fun _ _ _ _ => Ne.symm ne) _

theorem silent_high (e : D.step t x y) (hx : x ∈ U) :
    15 < (D.silent U t y).g := by
  have := D.prior_lt hx e.2.1
  simp only [silent]
  omega

theorem silent_three (U : Finset α) : three (D.copyAt U (D.silent U) D.len) = 0 := by
  apply D.copy_zero
  intro t x y e hx _
  have := D.silent_high e hx
  simp only [Hit.three,decide_eq_false_iff_not]
  omega

theorem silent_low (U : Finset α) (side : Bool) :
    faceLow side (D.copyAt U (D.silent U) D.len) = 0 := by
  apply D.copy_zero
  intro t x y e hx _
  have h := D.silent_high e hx
  simp [show (D.silent U t y).g ≠ 12 by omega]

theorem silent_script (U : Finset α) (side : Bool) :
    faceScript side (D.copyAt U (D.silent U) D.len) = [] := by
  apply D.copy_no_script
  intro t x y e hx _ h
  have := D.silent_high e hx
  have := (hit_three_eq.mp h).2
  omega

end Leg
end
end H30
