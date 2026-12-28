module

public import Sharp.Split

@[expose] public section

/-!
Generalisation of H30.Partners and H30.Assignment (ultimately H28, 4fa7f19).
A later column may have arbitrary free-label traffic. The last hit in each
row still controls all its partners that did not re-enter via gate r.
-/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

variable {D : Leg s} {U : Finset α}
variable {M N : Finset (α × α)}

namespace Leg
variable (D) (F : Nat → Prop)

theorem partners_wide (U : Finset α) (x : α) :
    ((D.swaps U F).filter fun p => p.1=x).image Prod.snd =
    U.filter (fun y => x ∈ U ∧ ∃ i, D.step i x y ∧ F (D.rank i y)) := by
  ext y
  rw [mem_image,mem_filter]
  constructor
  · rintro ⟨⟨u,v⟩,m,h⟩
    obtain ⟨p,e⟩ := mem_filter.mp m
    change u=x at e
    change v=y at h
    subst u v
    obtain ⟨a,b,c⟩ := D.mem_swaps.mp p
    exact ⟨b,a,c⟩
  · rintro ⟨b,a,c⟩
    exact ⟨(x,y),mem_filter.mpr ⟨D.mem_swaps.mpr ⟨a,b,c⟩,rfl⟩,rfl⟩

theorem row_cap_wide (window : ∀ g, F g → r < g ∧ g ≤ r+3) (sub : U ⊆ s) (out : Outward D U) (x : α) :
    ((D.swaps U F).filter fun p => p.1=x).card ≤ 3 + D.inside U r := by
  let hasHit := fun y => x ∈ U ∧ ∃ i, D.step i x y ∧ F (D.rank i y)
  let S := U.filter hasHit
  rw [← row_image,D.partners_wide F]
  change S.card ≤ _
  by_cases ne : S.Nonempty
  · let Q := fun t => ∃ y ∈ S, D.step t x y ∧ F (D.rank t y)
    obtain ⟨y,hy⟩ := ne
    obtain ⟨hx,i,e,bi⟩ := (mem_filter.mp hy).2
    obtain ⟨t,⟨v,hv,d,bt⟩,last⟩ :=
      lastHit Q D.len ⟨i,y,hy,e,bi⟩ (fun _ ⟨_,_,a,_⟩ => a.1.le)
    let low := fun z => D.rank t z < r
    have charge : S.filter low ⊆ (D.swaps U (fun g => g=r)).image Prod.snd := by
      intro z hz
      obtain ⟨m,below⟩ := mem_filter.mp hz
      obtain ⟨zu,_,j,ez,bj⟩ := mem_filter.mp m
      have jt := last j ⟨z,m,ez,bj⟩
      obtain ⟨u,w,st,gate⟩ := D.enter jt d.1.le (show r ≤ D.rank j z by
        have := window _ bj;omega) below
      exact mem_image.mpr ⟨(w,z),D.mem_swaps.mpr ⟨out st zu,zu,u,st,gate⟩,rfl⟩
    have small : (S.filter low).card ≤ D.inside U r :=
      (card_le_card charge).trans (card_image_le.trans (D.internal_card U _).ge)
    let R := S.filter (fun z => ¬low z)
    have inj : Set.InjOn (D.rank t) ↑R :=
      fun _ m _ n => D.rank_inj t (sub (mem_filter.mp (mem_filter.mp m).1).1)
        (sub (mem_filter.mp (mem_filter.mp n).1).1)
    have incl : R.image (D.rank t) ⊆ {r,r+1,D.rank t v} := by
      intro n hr
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
      obtain ⟨m,hi⟩ := mem_filter.mp hz
      obtain ⟨_,_,j,ez,bj⟩ := mem_filter.mp m
      have jt := last j ⟨z,m,ez,bj⟩
      simp only [mem_insert,mem_singleton]
      rcases lt_or_eq_of_le jt with a|a
      · have := D.rank_lt (D.after ez a d.1.le)
        have := (D.exchange d).1
        unfold low at hi
        have := window _ bt
        omega
      · subst j
        exact .inr (.inr (congrArg _ (D.single ez d).2))
    have large : R.card ≤ 3 := by
      rw [← card_image_of_injOn inj]
      apply (card_le_card incl).trans
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ (card_singleton _).le)))
    have split : (S.filter low).card + R.card = S.card :=
      card_filter_add_card_filter_not low
    omega
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty];omega

theorem col_cap_wide (U : Finset α) (y : α) :
    ((D.swaps U F).filter fun p => p.2=y).card = 0 ∨
    ∃ t x, D.step t x y ∧ F (D.rank t y) ∧
      ((D.swaps U F).filter fun p => p.2=y).card + (D.untouched U y).card ≤
        D.prior U t y := by
  let S := ((D.swaps U F).filter fun p => p.2=y).image Prod.fst
  have mem {x : α} : x ∈ S ↔ x ∈ U ∧ y ∈ U ∧ ∃ t, D.step t x y ∧ F (D.rank t y) := by
    constructor
    · intro hx
      obtain ⟨⟨u,v⟩,m,e⟩ := mem_image.mp hx
      obtain ⟨p,f⟩ := mem_filter.mp m
      change u=x at e
      change v=y at f
      subst u v
      exact D.mem_swaps.mp p
    · intro h
      exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨D.mem_swaps.mpr h,rfl⟩,rfl⟩
  rw [← col_image]
  by_cases ne : S.Nonempty
  · right
    obtain ⟨u,mu⟩ := ne
    obtain ⟨_,_,i,ei,bi⟩ := mem.mp mu
    obtain ⟨t,⟨x,e,b⟩,early⟩ := firstHit
      (fun j => ∃ z, D.step j z y ∧ F (D.rank j y)) ⟨i,u,ei,bi⟩
    refine ⟨t,x,e,b,?_⟩
    have dis : Disjoint S (D.untouched U y) := by
      apply disjoint_left.mpr
      intro z m n
      obtain ⟨_,_,j,d,_⟩ := mem.mp m
      exact (mem_filter.mp n).2.2 ⟨j,.inl d⟩
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro z mz
    rcases mem_union.mp mz with m|m
    · obtain ⟨zu,_,j,d,g⟩ := mem.mp m
      exact mem_filter.mpr ⟨zu,D.before d (early j ⟨z,d,g⟩)⟩
    · obtain ⟨zu,r,n⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨zu,(D.no_meet n e.1.le).mpr r⟩
  · left
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)

end Leg

namespace Share
variable (h : Share D U M N) (F : Nat → Prop)
include h

theorem covers_wide : D.swaps U F ⊆ M := by
  rintro ⟨x,y⟩ hx
  obtain ⟨u,v,t,e,_⟩ := D.mem_swaps.mp hx
  exact (h.here u v).mpr ⟨D.before e (Nat.zero_le _),
    fun n => (h.there n).2 ⟨t,.inl e⟩⟩

theorem col_witness_wide (y : α) :
    Rows.col (D.swaps U F) y = 0 ∨
    ∃ t x, D.step t x y ∧ F (D.rank t y) ∧
      Rows.col (D.swaps U F) y + Rows.row N y ≤ D.prior U t y := by
  rcases D.col_cap_wide F U y with a|⟨t,x,e,b,l⟩
  · exact .inl a
  · exact .inr ⟨t,x,e,b,(Nat.add_le_add_left (h.missed y) _).trans l⟩

end Share

end
end H30
