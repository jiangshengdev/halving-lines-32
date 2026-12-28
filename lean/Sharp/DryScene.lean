module

public import Mathlib.Data.Finset.Basic

public import Sharp.SortProfile
public import Sharp.DryCells

@[expose] public section

/-! Exact conversion of a no-free scene to the coupled three-profile
constraints. No tightness of the low-gate allocation is required. -/
namespace H30
noncomputable section
open Finset H30.Finite
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s}
variable {r g t u k : Nat} {x y z v w : α}

namespace Scene
variable (P : Scene 12 A B C)
include P

theorem dry_balance (zero : (spare 12 A B C).card = 0)
    (lo : 12 ≤ k) (hi : k ≤ 27) (ht : t ≤ A.len) :
    (A.home 12).card + A.front (B.home 12) k t + A.front (C.home 12) k t = k := by
  have sub := union_subset (union_subset (A.home_sub 12) (B.home_sub 12)) (C.home_sub 12)
  have h := A.front_union (disjoint_sdiff_self_right : Disjoint
    (A.home 12 ∪ B.home 12 ∪ C.home 12) (spare 12 A B C)) k t
  unfold spare at zero
  rw [union_sdiff_of_subset sub,A.full t (by have := P.size;omega),
    A.front_union (disjoint_union_left.mpr ⟨P.rot.rot.disj.symm,P.rot.disj⟩),
    A.front_union P.disj,A.home_low ht lo,card_eq_zero.mp zero] at h
  simpa [Leg.front] using h.symm

theorem dry_conflict (zero : (spare 12 A B C).card = 0)
    {i j : Nat} (lo : 13 ≤ g) (hi : g ≤ 15)
    (u : A.cell (B.home 12) g i) (v : A.cell (C.home 12) g j) :
    (A.home 12).card+i+j ≠ g := by
  obtain ⟨t,ht,_,ut,ut'⟩ := A.cell_front (B.home_sub _) u
  obtain ⟨n,hn,_,vn,vn'⟩ := A.cell_front (C.home_sub _) v
  rcases le_total t n with le|le
  · have := Outward.monotone P.right (g-1) le hn
    have := P.dry_balance zero (k:=g-1) (by omega) (by omega) hn
    omega
  · have := Outward.monotone P.right (g+1) le ht
    have := P.dry_balance zero (k:=g+1) (by omega) (by omega) hn
    omega

theorem dry_avoid (zero : (spare 12 A B C).card = 0) {l n : List Hit}
    (L : SharpProfile A B C l) (N : SharpProfile B C A n) :
    Avoid (A.home 12).card l n := by
  intro h hm j jm hl jr lo hi eq
  have left := L.first h hm hl ⟨lo,hi⟩
  have right := N.second j jm jr (by rw [←eq];exact ⟨lo,hi⟩)
  rw [←eq] at right
  exact P.dry_conflict zero lo hi left right

theorem dry_center (zero : (spare 12 A B C).card = 0) :
    A.gate 14 + (A.home 12).card =
      14 + A.inside (B.home 12) 14 + A.inside (C.home 12) 14 := by
  have a := P.drop (k:=14) (by decide) (by decide)
  have g := P.split_gate (k:=14) (by decide)
  rw [card_eq_zero.mp zero] at a g
  simp only [Leg.front,filter_empty,card_empty,sum_empty] at a g
  omega

theorem dry_cycle (zero : (spare 12 A B C).card = 0)
    {xs ys zs : List Hit} (L : SharpProfile C A B xs) (M : SharpProfile A B C ys)
    (N : SharpProfile B C A zs) :
    Finite.Cycle (A.home 12).card (B.home 12).card (C.home 12).card xs ys zs := by
  have z1 : (spare 12 B C A).card = 0 := by rw [spare_rot];exact zero
  have z2 : (spare 12 C A B).card = 0 := by rw [spare_rot];exact z1
  refine ⟨L.path,M.path,N.path,?_,P.dry_avoid zero M N,P.rot.dry_avoid z1 N L,
    P.rot.rot.dry_avoid z2 L M⟩
  have h := P.middle
  simp only [total3,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at h
  have := P.dry_center zero
  have := P.rot.dry_center z1
  have := P.rot.rot.dry_center z2
  have := P.population
  rw [L.center,M.center,N.center]
  omega

theorem dry_high (zero : (spare 12 A B C).card = 0)
    {xs ys zs : List Hit} (L : SharpProfile C A B xs) (M : SharpProfile A B C ys)
    (N : SharpProfile B C A zs) :
    88 ≤ weight xs + weight ys + weight zs :=
  (P.dry_cycle zero L M N).high (by have := P.population;omega) P.cap P.rot.cap P.rot.rot.cap

end Scene
end
end H30
