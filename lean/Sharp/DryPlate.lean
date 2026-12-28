module

public import Sharp.DryPartners

@[expose] public section

/-! If no internal low exchange occurs, initial outsiders of the
12-prefix stay outside it. Among such labels an incoming partner
set occupies at most the three intervening slots. -/
namespace H30.Dry
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s U V : Finset α} {A B C D E : Leg s}
variable {g t j i k n d : Nat} {x y z : α}


theorem far_stays (out : Outward D U) (low : D.inside U 12 = 0)
    (m : x ∈ farSet D U) (ht : t ≤ D.len) : 12 ≤ D.rank t x := by
  obtain ⟨xu,xl⟩ := mem_filter.mp m
  by_contra! bad
  obtain ⟨j,y,e,g⟩ := D.enter (Nat.zero_le t) ht (Nat.le_of_not_gt xl) bad
  have pos : 0 < D.inside U 12 := D.mass_pos.mpr ⟨j,y,x,e,out e xu,xu,g⟩
  omega

theorem near_shrinks (out : Outward D U) (low : D.inside U 12 = 0)
    (ht : t ≤ D.len) : (U.filter fun x => D.rank t x < 12) ⊆ nearSet D U := by
  intro x m
  obtain ⟨xu,l⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨xu,by
    by_contra h
    exact Nat.not_le_of_gt l (far_stays out low (mem_filter.mpr ⟨xu,h⟩) ht)⟩

/-- A position strip has its ordinary integer capacity. -/
theorem strip (sub : V ⊆ s) (lo : ∀ x ∈ V, i ≤ D.rank t x)
    (hi : ∀ x ∈ V, D.rank t x < j) : V.card ≤ j-i := by
  rw [← card_range (j-i)]
  apply card_le_card_of_injOn (fun x => D.rank t x - i)
  · intro x hx
    have := lo x hx
    have := hi x hx
    exact mem_range.mpr (by change D.rank t x - i < j-i; omega)
  · intro x hx y hy h
    change D.rank t x - i = D.rank t y - i at h
    have := lo x hx
    have := lo y hy
    exact D.rank_inj t (sub hx) (sub hy) (by omega)

theorem Faces.far_cap (K : Faces D E) (sub : U ⊆ s)
    (out : Outward D U) (opp : Outward E U)
    (low : D.inside U 12 = 0) (low' : E.inside U 12 = 0)
    (hy : y ∈ farSet D U) :
    (pals D E (farSet D U) y).card ≤ 3 := by
  have sub' : farSet D U ⊆ U := filter_subset _ _
  rcases K.witness (farSet D U) y with p|⟨t,x,e,b,pre⟩
  · have := second_charge opp sub (sub' hy) (pals_sub.trans sub') p
    omega
  · exact strip (D:=D) (t:=t) (i:=12) (j:=15) (pals_sub.trans (sub'.trans sub))
      (fun _ m => far_stays out low (pals_sub m) e.1.le)
      (fun z m => (D.rank_lt (pre z m)).trans_le b.2)

theorem Faces.far_total (K : Faces D E) (sub : U ⊆ s)
    (out : Outward D U) (opp : Outward E U)
    (low : D.inside U 12 = 0) (low' : E.inside U 12 = 0) :
    (∑ y ∈ farSet D U, (pals D E (farSet D U) y).card) +
      Lengths.pairs ((farSet D U).card - 3) ≤ Lengths.pairs (farSet D U).card := by
  let V := farSet D U
  have sub' : V ⊆ s := (filter_subset _ _).trans sub
  have small := D.prior_sum sub' 0
  simp only [Nat.sub_zero] at small
  rw [← small,← D.prior_sum sub' 3,← sum_add_distrib]
  apply Rows.sum_mono
  intro y hy
  have := K.far_cap sub out opp low low' hy
  have a := K.rank_cap V y
  unfold V at a ⊢
  omega

/-- First drop at gate 12. The outgoing label came from slot 12,
and lands in slot 13. -/
structure FirstDrop (D : Leg s) (U : Finset α) (j : Nat) : Prop where
  early : ∀ t, t ≤ j → D.front U 12 t = D.front U 12 0
  loss : D.front U 12 (j+1) < D.front U 12 0
  step : ∃ x y, D.step j x y ∧ x ∈ U ∧ y ∉ U ∧ D.rank j y = 12

theorem first_loss (out : Outward D U) (decline : D.front U 12 D.len < D.front U 12 0) :
    ∃ j, FirstDrop D U j := by
  obtain ⟨n,loss,least⟩ := firstHit (fun t => D.front U 12 t < D.front U 12 0) ⟨_,decline⟩
  have bound := least _ decline
  cases n with
  | zero => exact (Nat.lt_irrefl _ loss).elim
  | succ j =>
    have early (t : Nat) (h : t ≤ j) : D.front U 12 t = D.front U 12 0 := by
      have hi := h.trans ((Nat.le_succ j).trans bound)
      exact le_antisymm (out.monotone 12 (Nat.zero_le _) hi)
        (le_of_not_gt fun l => Nat.not_succ_le_self j ((least t l).trans h))
    refine ⟨j,early,loss,?_⟩
    have h := out.flow 12 (t:=j) bound
    rw [early j le_rfl] at h
    have b : 0 < D.depart U 12 j := by omega
    exact hit_pos.mp b

theorem FirstDrop.within (f : FirstDrop D U j) : j+1 ≤ D.len := by
  obtain ⟨_,_,e,_⟩ := f.step
  exact e.1

theorem FirstDrop.far_clear (f : FirstDrop D U j) (out : Outward D U)
    (low : D.inside U 12 = 0) (sub : U ⊆ s) (hy : y ∈ farSet D U) : 13 ≤ D.rank (j+1) y := by
  obtain ⟨x,v,e,hx,_,g⟩ := f.step
  have hi := far_stays (t:=j+1) out low hy e.1
  have prev := far_stays out low hy e.1.le
  have a := D.exchange e
  have ne : y ≠ x := by rintro rfl;omega
  have neq : D.rank (j+1) y ≠ D.rank (j+1) x :=
    fun q => ne (D.rank_inj _ (sub (mem_filter.mp hy).1) (sub hx) q)
  omega

end
end H30.Dry
