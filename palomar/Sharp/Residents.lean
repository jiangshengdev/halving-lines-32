module

public import Mathlib.Data.Finset.Basic

public import Sharp.Entry

@[expose] public section

/-! Partition by residents of the first r slots. No assumption of complete coverage. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

namespace Leg
variable (D : Leg s)

def home (r : Nat) := D.w.stay r D.a D.b
@[simp] theorem rev_home (r : Nat) : D.rev.home r = D.home r := rfl
theorem home_sub (r : Nat) : D.home r ⊆ s := D.w.stay_sub _ _ _
theorem mem_home : x ∈ D.home r ↔ x ∈ s ∧ ∀ t, t ≤ D.len → D.rank t x < r := by
  rw [home,D.w.mem_stay]
  refine and_congr_right' ⟨fun h t ht => h _ (D.bounds ht).1 (D.bounds ht).2,?_⟩
  intro h i lo hi
  obtain ⟨j,l,rfl⟩ := D.stamp_surj lo hi
  exact h j l

theorem stays (hx : x ∈ D.home r) (ht : t ≤ D.len) : D.rank t x < r :=
  (D.mem_home.mp hx).2 t ht

theorem leaves (hx : x ∈ s) (no : x ∉ D.home r) :
    ∃ t, t ≤ D.len ∧ r ≤ D.rank t x := by
  by_contra! h
  exact no (D.mem_home.mpr ⟨hx,h⟩)

theorem home_away (e : D.step t x y) (hi : r ≤ D.rank t y) :
    x ∉ D.home r ∧ y ∉ D.home r := by
  have h := D.exchange e
  exact ⟨fun m => by have := D.stays (t:=t+1) m e.1;omega,fun m => by have := D.stays m e.1.le;omega⟩

theorem home_low (ht : t ≤ D.len) (hk : r ≤ k) :
    D.front (D.home r) k t = (D.home r).card :=
  D.all_low fun _ m => lt_of_lt_of_le (D.stays m ht) hk
end Leg

def spare (r : Nat) (A B C : Leg s) := s \ (A.home r ∪ B.home r ∪ C.home r)

@[simp] theorem mem_spare : x ∈ spare r A B C ↔
    x ∈ s ∧ x ∉ A.home r ∧ x ∉ B.home r ∧ x ∉ C.home r := by
  simp [spare,not_or]

theorem spare_rot (r : Nat) (A B C : Leg s) :
    spare r B C A = spare r A B C := by ext; simp only [mem_spare];tauto

theorem spare_dual (r : Nat) (A B C : Leg s) :
    spare r A.rev C.rev B.rev = spare r A B C := by
  ext; simp only [mem_spare,Leg.rev_home];tauto

namespace Scene
variable (P : Scene r A B C)
include P
theorem last (hx : x ∈ B.home r) : r+3 ≤ A.rank A.len x := by
  have := P.ab.ranks (B.home_sub _ hx)
  have := B.stays hx (Nat.zero_le _)
  have := P.size
  omega

theorem first (hx : x ∈ C.home r) : r+3 ≤ A.rank 0 x := by
  have := P.ca.ranks (C.home_sub _ hx)
  have := C.stays hx le_rfl
  have := P.size
  omega

theorem disj : Disjoint (A.home r) (B.home r) := by
  apply disjoint_left.mpr
  intro x hx hy
  have := P.last hy
  have := A.stays hx le_rfl
  omega

theorem cap : (A.home r).card ≤ r := by
  rw [← A.home_low (Nat.zero_le _) le_rfl]
  exact le_trans (card_le_card (filter_subset_filter _ (A.home_sub r)))
    (A.full 0 (by have := P.size;omega)).le

theorem right : Outward A (B.home r) := by
  intro t x y e hy
  by_contra xout
  obtain ⟨u,l,high⟩ := B.leaves (A.domain e.2.1).1 xout
  have n := (P.toChain.one (x:=x) (y:=y) ⟨t,.inl e⟩).1
  have pre := (P.ab y x).mp (A.after e e.1 le_rfl)
  have cmp := B.rank_lt ((B.no_meet n l).mpr pre)
  have := B.stays hy l
  omega

theorem left : Outward A.rev (C.home r) := P.dual.right

theorem from_left (e : A.step t x y) (hx : x ∈ C.home r) : y ∈ C.home r :=
  P.left (A.back_step e) hx

theorem population : (A.home r).card + (B.home r).card + (C.home r).card +
    (spare r A B C).card = 2*r+3 := by
  have h := card_sdiff_add_card_eq_card
    (union_subset (union_subset (A.home_sub r) (B.home_sub r)) (C.home_sub r))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨P.rot.rot.disj.symm,P.rot.disj⟩),
    card_union_of_disjoint P.disj,P.size] at h
  exact (Nat.add_comm _ _).trans h

theorem balance (lo : r ≤ k) (hi : k ≤ r+3) (ht : t ≤ A.len) :
    (A.home r).card + A.front (B.home r) k t + A.front (C.home r) k t +
      A.front (spare r A B C) k t = k := by
  have sub := union_subset (union_subset (A.home_sub r) (B.home_sub r)) (C.home_sub r)
  have h := A.front_union (disjoint_sdiff_self_right : Disjoint
    (A.home r ∪ B.home r ∪ C.home r) (spare r A B C)) k t
  rw [union_sdiff_of_subset sub,
    A.full t (by have := P.size;omega),
    A.front_union (disjoint_union_left.mpr ⟨P.rot.rot.disj.symm,P.rot.disj⟩),
    A.front_union P.disj,A.home_low ht lo] at h
  exact h.symm

theorem drop (lo : r ≤ k) (hi : k ≤ r+3) :
    A.exits (B.home r) k + A.front (spare r A B C) k 0 + (A.home r).card = k := by
  have h := P.balance lo hi (Nat.zero_le _)
  have e := Outward.drop P.right k
  rw [A.all_high (fun _ m => hi.trans (P.first m))] at h
  rw [A.all_high (fun _ m => hi.trans (P.last m))] at e
  omega

end Scene
end
end H30
