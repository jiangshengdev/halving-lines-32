module

public import Sharp.SortProfile

@[expose] public section

/-! Count a group's internal band activity by partner sets, orienting
all pairs by the first outward order. Both directions are retained in
the definition, so that a restriction to a terminal segment on one
side can be counted afresh in the reverse orientation. -/
namespace H30.Dry
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s U V : Finset α} {A B C D E : Leg s}
variable {g t j i k n d : Nat} {x y z : α}

structure Faces (D E : Leg s) : Prop where
  opposite : ∀ {x y}, D.start x y ↔ E.start y x
  apart : ∀ {x y}, D.meets x y → ¬ E.meets x y

theorem Faces.flip (h : Faces D E) : Faces E D :=
  ⟨h.opposite.symm, fun a b => h.apart b a⟩

theorem faces (K : Chain A B C) : Faces A C.rev := by
  refine ⟨fun {x y} => ?_,fun h m => (K.one h).2 (C.rev_meets.mp m)⟩
  rw [C.rev_start,K.ca]

def struck (D : Leg s) (x y : α) :=
  ∃ t, D.step t x y ∧ band (D.rank t y)

def pals (D E : Leg s) (U : Finset α) (y : α) :=
  U.filter fun x => struck D x y ∨ struck E y x

theorem pals_sub : pals D E U y ⊆ U := filter_subset _ _

@[simp] theorem mem_pals : x ∈ pals D E U y ↔
    x ∈ U ∧ (struck D x y ∨ struck E y x) := mem_filter

theorem struck.meet (h : struck D x y) : D.meets x y := by
  obtain ⟨t,e,_⟩ := h
  exact ⟨t,.inl e⟩

theorem struck.start (h : struck D x y) : D.start x y := by
  obtain ⟨t,e,_⟩ := h
  exact D.before e (Nat.zero_le _)

theorem Faces.before (K : Faces D E) (m : x ∈ pals D E U y) : D.start x y :=
  (mem_pals.mp m).2.elim struck.start (fun h => K.opposite.mpr h.start)

theorem Faces.rank_cap (K : Faces D E) (U : Finset α) (y : α) :
    (pals D E U y).card ≤ D.prior U 0 y := by
  apply card_le_card
  exact fun _ m => mem_filter.mpr ⟨pals_sub m,K.before m⟩

theorem Faces.single (K : Faces D E) (h : struck D x y) (f : struck E y x) : False := by
  obtain ⟨j,e,_⟩ := f
  exact K.apart h.meet ⟨j,.inr e⟩

theorem group_sub (D : Leg s) (U : Finset α) : D.swaps U band ⊆ U ×ˢ U := by
  intro p m
  obtain ⟨hx,hy,_⟩ := D.mem_swaps.mp m
  exact mem_product.mpr ⟨hx,hy⟩

theorem Faces.count (K : Faces D E) (hy : y ∈ U) :
    (pals D E U y).card =
    Rows.col (D.swaps U band) y + Rows.row (E.swaps U band) y := by
  rw [Rows.col_eq (group_sub D U),Rows.row_eq (group_sub E U)]
  let L := U.filter fun x => (x,y) ∈ D.swaps U band
  let R := U.filter fun x => (y,x) ∈ E.swaps U band
  have eq : pals D E U y = L ∪ R := by
    ext x
    simp only [L,R,mem_pals,mem_union,mem_filter,D.mem_swaps,E.mem_swaps,hy,struck]
    by_cases hx : x ∈ U <;> simp [hx]
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro x a b
    exact K.single (D.mem_swaps.mp (mem_filter.mp a).2).2.2
      (E.mem_swaps.mp (mem_filter.mp b).2).2.2
  exact (congrArg Finset.card eq).trans (card_union_of_disjoint dis)

theorem Faces.total (K : Faces D E) (U : Finset α) :
    ∑ y ∈ U, (pals D E U y).card = D.area U 12 + E.area U 12 := by
  rw [sum_congr rfl (fun _ m => K.count m),sum_add_distrib,
    Rows.sum_col (group_sub D U),Rows.sum_row (group_sub E U)]
  exact congrArg₂ Nat.add (D.internal_card U band).symm (E.internal_card U band).symm

/-- Initial prefix and complementary suffix at the low gate. -/
def nearSet (D : Leg s) (U : Finset α) := U.filter fun x => D.rank 0 x < 12

def farSet (D : Leg s) (U : Finset α) := U.filter fun x => ¬ D.rank 0 x < 12

theorem far_order (K : Faces D E) (hy : y ∈ farSet E U) :
    pals D E U y = pals D E (farSet E U) y := by
  have l := (mem_filter.mp hy).2
  ext x
  rw [mem_pals,mem_pals,farSet,mem_filter]
  refine ⟨fun h => ?_,fun h => ⟨h.1.1,h.2⟩⟩
  have cmp := E.rank_lt (K.opposite.mp (K.before (mem_pals.mpr h)))
  exact ⟨⟨h.1,by omega⟩,h.2⟩

theorem Faces.split (K : Faces D E) (U : Finset α) :
    D.area U 12 + E.area U 12 =
      (∑ y ∈ nearSet E U, (pals D E U y).card) +
      (∑ y ∈ farSet E U, (pals E D (farSet E U) y).card) := by
  have swap : (∑ y ∈ farSet E U, (pals D E U y).card) =
      ∑ y ∈ farSet E U, (pals E D (farSet E U) y).card := by
    rw [sum_congr rfl (fun y m => congrArg Finset.card (far_order K (y:=y) m)),
      K.total,K.flip.total,Nat.add_comm]
  rw [← swap,← K.total]
  exact (sum_filter_add_sum_filter_not U (fun y => E.rank 0 y < 12)
    (fun y => (pals D E U y).card)).symm

/-- Either every counted partner is a row partner on the second face,
or they all lie before the right slot at the first incoming band hit. -/
theorem Faces.witness (K : Faces D E) (U : Finset α) (y : α) :
    (∀ x ∈ pals D E U y, struck E y x) ∨
    ∃ t x, D.step t x y ∧ band (D.rank t y) ∧
      ∀ z ∈ pals D E U y, D.R t z y := by
  by_cases h : ∃ t, ∃ x ∈ U, D.step t x y ∧ band (D.rank t y)
  · obtain ⟨t,⟨x,_,e,b⟩,first⟩ := firstHit _ h
    right
    refine ⟨t,x,e,b,?_⟩
    intro z m
    rcases (mem_pals.mp m).2 with f|f
    · obtain ⟨j,d,u⟩ := f
      exact D.before d (first j ⟨z,pals_sub m,d,u⟩)
    · have no : ¬D.meets z y := by
        intro a
        obtain ⟨j,r,_⟩ := f
        exact K.apart a ⟨j,.inr r⟩
      exact (D.no_meet no e.1.le).mpr (K.before m)
  · left
    intro x m
    refine (mem_pals.mp m).2.resolve_left ?_
    rintro ⟨t,e,b⟩
    exact h ⟨t,x,pals_sub m,e,b⟩

theorem second_charge (out : Outward E U) (sub : U ⊆ s) (hy : y ∈ U)
    (z : V ⊆ U) (h : ∀ x ∈ V, struck E y x) : V.card ≤ 3 + E.inside U 12 := by
  have b := E.row_cap sub out y
  rw [←Leg.row_image,E.partners] at b
  exact le_trans (card_le_card fun x m => mem_filter.mpr ⟨z m,hy,h x m⟩) b

end
end H30.Dry
