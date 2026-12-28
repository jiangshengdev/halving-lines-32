module

public import Sharp.DryReverse

@[expose] public section

/-! Central occupancy bound for arbitrary projection sizes. Count local
indices directly, including possible ninth or higher indices that are
outside the three small 48-bit tables. -/
namespace H30.Finite
open Finset

def centerSet (hs : List Hit) := (hs.filter (fun h => h.g == 14)).toFinset

def centers (s : Bool) (hs : List Hit) :=
  (centerSet hs).filter fun h => h.second = s

@[simp] theorem mem_centers {s : Bool} {hs : List Hit} {h : Hit} :
    h ∈ centers s hs ↔ h ∈ hs ∧ h.g = 14 ∧ h.second = s := by
  simp only [centers,centerSet,mem_filter,List.mem_toFinset,List.mem_filter,beq_iff_eq,and_assoc]

theorem centers_weight (hs : List Hit) :
    weight hs + (centers false hs).card + (centers true hs).card = 2*mid hs := by
  rw [Nat.add_assoc]
  have eq : (centers false hs).card + (centers true hs).card = (centerSet hs).card := by
    have d : Disjoint (centers false hs) (centers true hs) := by
      apply disjoint_left.mpr
      intro h x y
      exact Bool.false_ne_true ((mem_centers.mp x).2.2.symm.trans (mem_centers.mp y).2.2)
    rw [← card_union_of_disjoint d]
    apply congrArg Finset.card
    ext h
    rw [mem_union,mem_centers,mem_centers]
    simp only [centerSet,List.mem_toFinset,List.mem_filter,beq_iff_eq]
    cases h.second <;> simp
  rw [eq]
  exact weight_eq _

variable {s : Bool} {hs js : List Hit} {k a b n : Nat} {h j : Hit}

theorem center_bounds (p : Projection k a b none 0 hs) (m : h ∈ centers s hs) :
    0 < h.i ∧ h.i ≤ 14-(if s then b else a) := by
  obtain ⟨mem,g,side0⟩ := mem_centers.mp m
  obtain ⟨c,hc,eq,pos,_⟩ := Walk.origin p mem
  have le : (if c.second then b else a) ≤ c.shift := by
    simp only [columns,List.mem_append,List.mem_reverse,side,List.mem_map] at hc
    rcases hc with ⟨e,_,rfl⟩|⟨e,_,rfl⟩ <;> simp
  rw [eq] at g side0
  simp only [Col.event] at g side0
  rw [side0] at le
  exact ⟨pos,by omega⟩

theorem center_index_inj (s : Bool) (hs : List Hit) : Set.InjOn Hit.i ↑(centers s hs) := by
  rintro ⟨u,g,i⟩ x ⟨v,f,l⟩ y eq
  obtain ⟨_,rfl,rfl⟩ := mem_centers.mp x
  obtain ⟨_,w,z⟩ := mem_centers.mp y
  simp only at eq w z ⊢
  simp [w,z,eq]

theorem center_budget (p : Projection k a b none 0 hs) (q : Projection n k a none 0 js)
    (av : Avoid a hs js) :
    (centers false hs).card + (centers true js).card ≤ (14-a)+1 := by
  let d := 14-a
  let other (j : Hit) := d-j.i
  have l (h : Hit) (m : h ∈ centers false hs) : 0 < h.i ∧ h.i ≤ d :=
    center_bounds p m
  have r (j : Hit) (m : j ∈ centers true js) : 0 < j.i ∧ j.i ≤ d :=
    center_bounds q m
  have inj : Set.InjOn other ↑(centers true js) := by
    intro x mx y my eq
    apply center_index_inj _ _ mx my
    have := r x mx
    have := r y my
    unfold other at eq
    omega
  have dis : Disjoint ((centers false hs).image Hit.i) ((centers true js).image other) := by
    apply disjoint_left.mpr
    intro i hi ni
    obtain ⟨h,m,rfl⟩ := mem_image.mp hi
    obtain ⟨j,t,eq⟩ := mem_image.mp ni
    have := l h m
    have := r j t
    obtain ⟨u,g,a0⟩ := mem_centers.mp m
    obtain ⟨v,f,b0⟩ := mem_centers.mp t
    have := av h u j v a0 b0 (by omega) (by omega) (by omega)
    unfold other d at eq
    unfold d at *
    omega
  have incl : (centers false hs).image Hit.i ∪ (centers true js).image other ⊆ range (d+1) := by
    intro i hi
    rw [mem_range]
    rcases mem_union.mp hi with a0|b0
    · obtain ⟨h,m,rfl⟩ := mem_image.mp a0
      exact Nat.lt_succ_of_le (l _ m).2
    · obtain ⟨j,m,rfl⟩ := mem_image.mp b0
      exact Nat.lt_succ_of_le (Nat.sub_le _ _)
  have h := card_le_card incl
  rw [card_union_of_disjoint dis,card_image_of_injOn (center_index_inj _ _),
    card_image_of_injOn inj,card_range] at h
  exact h

/-- Numerical and mask hypotheses for the three projections share
the very same lists of events. -/
structure Cycle (a b c : Nat) (xs ys zs : List Hit) : Prop where
  left : Projection a c b none 0 xs
  middle : Projection b a c none 0 ys
  right : Projection c b a none 0 zs
  hits : mid xs + mid ys + mid zs = 53
  first : Avoid a ys zs
  second : Avoid b zs xs
  third : Avoid c xs ys

theorem Cycle.high {a b c : Nat} {xs ys zs : List Hit}
    (D : Cycle a b c xs ys zs) (total : a+b+c = 27)
    (ha : a ≤ 12) (hb : b ≤ 12) (hc : c ≤ 12) :
    88 ≤ weight xs + weight ys + weight zs := by
  have := center_budget D.middle D.right D.first
  have := center_budget D.right D.left D.second
  have := center_budget D.left D.middle D.third
  have := centers_weight xs
  have := centers_weight ys
  have := centers_weight zs
  have := D.hits
  omega

end H30.Finite
