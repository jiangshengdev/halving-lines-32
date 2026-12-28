module

public import Sharp.DryPlate

@[expose] public section

/-! If the incoming slot budget is attained before the first low loss,
all prefix labels pay. One of these must pay on the first face. Any
later return through gate 16 would then give an uncounted early partner.
This restricts the labels attaining the full budget to three slots. -/
namespace H30.Dry
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s U V : Finset α} {A B C D E : Leg s}
variable {g t j i k n d : Nat} {x y z : α}

theorem enter_later (h : j ≤ t) (ht : t ≤ D.len) (pre : k ≤ D.rank j x) (post : D.rank t x < k) :
    ∃ i y, j ≤ i ∧ D.step i y x ∧ D.rank i x = k := by
  obtain ⟨n,⟨jn,lt⟩,min⟩ :=
    firstHit (fun n => j ≤ n ∧ D.rank n x < k) ⟨t,h,post⟩
  have nt := min t ⟨h,post⟩
  have before : j < n := by
    apply Nat.lt_of_not_ge
    intro nj
    have e := le_antisymm nj jn
    rw [e] at lt
    omega
  cases n with
  | zero => omega
  | succ n =>
    have hi : k ≤ D.rank n x :=
      Nat.le_of_not_gt fun low => by have := min n ⟨by omega,low⟩; omega
    change D.rank (n+1) x < k at lt
    by_cases step : ∃ u v, D.step n u v
    · obtain ⟨u,v,e⟩ := step
      obtain ⟨a,b,c⟩ := D.exchange e
      by_cases xu : x=u
      · subst u;omega
      by_cases xv : x=v
      · subst v;exact ⟨n,u,by omega,e,by omega⟩
      have := D.unchanged e xu xv
      omega
    · have := D.idle_rank (t:=n) (by omega) step x
      omega


theorem strip_front (sub : U ⊆ s) (D : Leg s) (t : Nat) :
    D.front U 15 t ≤ D.front U 12 t + 3 := by
  let V := U.filter fun x => D.rank t x < 15
  let W := U.filter fun x => D.rank t x < 12
  have le : W ⊆ V := by
    intro x h
    obtain ⟨m,l⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨m,by omega⟩
  have diff : (V \ W).card ≤ 3 := by
    apply strip (D:=D) (t:=t) (i:=12) (j:=15)
    · exact (sdiff_subset.trans (filter_subset _ _)).trans sub
    · intro x h
      obtain ⟨v,w⟩ := mem_sdiff.mp h
      exact Nat.le_of_not_gt fun lt => w (mem_filter.mpr ⟨(mem_filter.mp v).1,lt⟩)
    · exact fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have := card_sdiff_add_card_eq_card le
  change V.card ≤ W.card + 3
  omega

theorem FirstDrop.keep (f : FirstDrop D U j) (out : Outward D U) (low : D.inside U 12 = 0)
    (m : z ∈ nearSet D U) (h : t ≤ j) : D.rank t z < 12 := by
  have u := near_shrinks out low (h.trans ((Nat.le_succ j).trans f.within))
  have e := eq_of_subset_of_card_le u (f.early t h).ge
  exact (mem_filter.mp (e.symm ▸ m : z ∈ U.filter fun x => D.rank t x < 12)).2

theorem Faces.paid (K : Faces D E) (out : Outward D U) (opp : Outward E U)
    (sub : U ⊆ s) (cheap : 3 + E.inside U 12 < D.front U 12 0) (hy : y ∈ U) :
    (pals D E U y).card ≤ D.front U 12 0 + 3 := by
  rcases K.witness U y with p|⟨t,x,e,b,pre⟩
  · have := second_charge opp sub hy pals_sub p
    omega
  · have pay : (pals D E U y).card ≤ D.front U 15 t :=
      card_le_card fun z m =>
        mem_filter.mpr ⟨pals_sub m,(D.rank_lt (pre z m)).trans_le b.2⟩
    have := strip_front sub D t
    have := out.monotone 12 (Nat.zero_le _) e.1.le
    omega

theorem Faces.saturated (K : Faces D E) (out : Outward D U) (opp : Outward E U)
    (sub : U ⊆ s) (cheap : 3 + E.inside U 12 < D.front U 12 0) (hy : y ∈ U)
    (f : FirstDrop D U j) (low : D.inside U 12 = 0)
    (sat : (pals D E U y).card = D.front U 12 0 + 3) :
    D.rank (j+1) y < 16 := by
  rcases K.witness U y with p|⟨t,x,e,b,pre⟩
  · have := second_charge opp sub hy pals_sub p
    omega
  have subp : pals D E U y ⊆ U.filter (fun z => D.rank t z < 15) :=
    fun z m => mem_filter.mpr ⟨pals_sub m,(D.rank_lt (pre z m)).trans_le b.2⟩
  have pay : (pals D E U y).card ≤ D.front U 15 t := card_le_card subp
  have bound := strip_front sub D t
  have mt := out.monotone 12 (Nat.zero_le _) e.1.le
  have all := eq_of_subset_of_card_le subp (show D.front U 15 t ≤ _ by omega)
  have early : t ≤ j := by
    by_contra! late
    have := out.monotone 12 (show j+1 ≤ t from late) e.1.le
    have := f.loss
    omega
  have included : nearSet D U ⊆ pals D E U y := by
    rw [all]
    intro z m
    have := f.keep out low m early
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,by omega⟩
  have one : ∃ z ∈ nearSet D U, struck D z y := by
    by_contra! h
    have debt := second_charge opp sub hy (show nearSet D U ⊆ U from filter_subset _ _)
      (fun z m => (mem_pals.mp (included m)).2.resolve_left (h z m))
    exact (Nat.not_le_of_gt cheap) debt
  obtain ⟨z,m,k,d,bk⟩ := one
  have jk : j+1 ≤ k := by
    by_contra! kj
    have := f.keep out low m (show k ≤ j by omega)
    have := D.exchange d
    have := bk.1
    omega
  by_contra! late
  obtain ⟨u,v,ju,q,g⟩ := enter_later jk d.1.le late (Nat.lt_succ_of_le bk.2)
  have p : v ∈ pals D E U y := by
    rw [all]
    have l := D.rank_lt (D.before q (early.trans ((Nat.le_succ _).trans ju)))
    exact mem_filter.mpr ⟨out q hy,l.trans_le b.2⟩
  rcases (mem_pals.mp p).2 with q'|q'
  · obtain ⟨r,r',b'⟩ := q'
    have := D.unique q r'
    subst r
    have := b'.2
    omega
  · obtain ⟨r,r',_⟩ := q'
    exact K.apart (x:=v) (y:=y) ⟨u,.inl q⟩ ⟨r,.inr r'⟩

end
end H30.Dry
