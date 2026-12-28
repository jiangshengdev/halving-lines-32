module

public import Sharp.DryLimit

@[expose] public section

/-! Sum of the two partner budgets when the group of size twelve faces
eight background labels on one side and seven on the other. -/
namespace H30.Dry
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s U V : Finset α} {A B C D E : Leg s}
variable {g t j i k n d : Nat} {x y z : α}

theorem Faces.high (K : Faces D E) (out : Outward D U) (opp : Outward E U)
    (sub : U ⊆ s) (cheap : 3 + E.inside U 12 < D.front U 12 0)
    (group : V ⊆ farSet D U)
    (decline : D.front U 12 D.len < D.front U 12 0) (low : D.inside U 12 = 0) :
    (∑ y ∈ V, (pals D E U y).card) ≤ V.card * (D.front U 12 0 + 2) + 3 := by
  obtain ⟨j,f⟩ := first_loss out decline
  let n := D.front U 12 0
  let sat (y : α) := (pals D E U y).card = n + 3
  have small : (V.filter sat).card ≤ 3 := by
    apply strip (D:=D) (t:=j+1) (i:=13) (j:=16)
    · exact ((filter_subset _ _).trans (group.trans (filter_subset _ _))).trans sub
    · exact fun _ h => f.far_clear out low sub (group (mem_filter.mp h).1)
    · intro y h
      obtain ⟨m,p⟩ := mem_filter.mp h
      exact K.saturated out opp sub cheap (mem_filter.mp (group m)).1 f low p
  calc
    _ ≤ ∑ y ∈ V, (n + 2 + hit (sat y)) := by
      apply Rows.sum_mono
      intro y m
      have cap : (pals D E U y).card ≤ n + 3 :=
        K.paid out opp sub cheap (mem_filter.mp (group m)).1
      by_cases h : sat y
      · rw [hit_yes h]
        omega
      · rw [hit_no h]
        unfold sat at h
        omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,sum_hit]
      exact Nat.add_le_add_left small _

theorem Faces.twelve (K : Faces D E) (sub : U ⊆ s)
    (out : Outward D U) (opp : Outward E U)
    (low : D.inside U 12 = 0) (low' : E.inside U 12 = 0)
    (du : D.front U 12 0 = 4) (eu : E.front U 12 0 = 5)
    (post : D.front U 12 D.len = 0)
    (group : nearSet E U ⊆ farSet D U)
    (size : U.card = 12) :
    D.area U 12 + E.area U 12 ≤ 48 := by
  have h := K.high out opp sub (by omega) group (by omega) low
  have r := K.flip.far_total sub opp out low' low
  have first : (nearSet E U).card = 5 := eu
  have last : (farSet E U).card = 7 := by
    have both : (nearSet E U).card + (farSet E U).card = U.card :=
      by simpa only [nearSet,farSet,sum_const,smul_eq_mul,Nat.mul_one] using
           sum_filter_add_sum_filter_not U (fun x => E.rank 0 x < 12) (fun _ => (1:Nat))
    omega
  rw [first,du] at h
  rw [last] at r
  rw [K.split]
  exact (Nat.add_le_add h (show _ ≤ 15 from by
    norm_num [Lengths.pairs] at r; omega)).trans (by decide)

end
end H30.Dry

namespace H30.Scene
open Finset Dry
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}
variable (P : Scene 12 A B C)
include P

theorem separation : nearSet C.rev (B.home 12) ⊆ farSet A (B.home 12) := by
  intro y h
  obtain ⟨m,l⟩ := mem_filter.mp h
  rw [C.rev_rank (Nat.zero_le _),Nat.sub_zero] at l
  have := P.ca.ranks (B.home_sub _ m)
  have := P.size
  exact mem_filter.mpr ⟨m,by omega⟩

theorem dry_front (zero : (spare 12 A B C).card = 0) :
    A.front (B.home 12) 12 0 + (A.home 12).card = 12 := by
  have u := P.balance (k:=12) le_rfl (by decide) (Nat.zero_le _)
  rw [A.all_high (U:=C.home 12) (fun _ m => by have := P.first m;omega)] at u
  have v : A.front (spare 12 A B C) 12 0 ≤ (spare 12 A B C).card :=
    card_le_card (filter_subset _ _)
  omega

theorem dry_twelve (zero : (spare 12 A B C).card = 0)
    (a : (A.home 12).card = 8) (b : (B.home 12).card = 12) (c : (C.home 12).card = 7)
    (low : A.inside (B.home 12) 12 = 0) (low' : C.inside (B.home 12) 12 = 0) :
    A.area (B.home 12) 12 + C.area (B.home 12) 12 ≤ 48 := by
  have u := P.dry_front zero
  have v := P.rot.rot.dual.dry_front (by rw [spare_dual,spare_rot,spare_rot];exact zero)
  simp only [Leg.rev_home] at v
  rw [← C.area_rev]
  exact (faces P.toChain).twelve (B.home_sub _) P.right P.rot.rot.left
    low (by rw [Leg.inside_rev];exact low') (by omega) (by omega)
    (A.all_high (fun _ m => by have := P.last m;omega)) P.separation b

end
end H30.Scene
