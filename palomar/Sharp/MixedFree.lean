module

public import Sharp.MixedPotential
public import Sharp.MixedPairs

@[expose] public section

/-! At a band gate, a free mover either overtakes a member of the incoming
group or another free label. Bounding all such moves and debiting the free
occupants of each initial prefix accounts for both endpoint charges. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}


namespace Scene
variable (P : Scene r A B C)
include P

theorem free_interval (hz : z ∈ spare r A B C) :
    A.mass (fun x _ g => x=z ∧ wide r g) +
      (r - (A.home r).card - A.prior (spare r A B C) 0 z - A.prior (B.home r) 0 z) ≤
    min (A.rev.prior (C.home r) 0 z) (r+3-(A.home r).card-A.rev.prior (spare r A B C) 0 z)
      + A.passed (spare r A B C) A.len z := by
  rw [A.prior_flipped,A.prior_flipped]
  apply A.charged_interval (A.credit (C.home r) (spare r A B C) z) z r _ _ (P.credit_mono hz)
  · obtain ⟨t,ht,lo⟩ := A.leaves (mem_spare.mp hz).1 (mem_spare.mp hz).2.1
    have h := (P.credit_lower hz ht lo).trans (P.credit_mono hz ht le_rfl)
    have := A.prior_bound hz A.len
    have := P.few
    unfold Leg.credit at h
    omega
  · intro t y e g
    unfold wide at g
    have near := (A.exchange e).1
    have h := P.credit_mono hz (show t+1 ≤ A.len from e.1) le_rfl
    have up := P.credit_upper hz e.1.le (by omega)
    have strict := P.credit_strict hz e (by omega)
    refine ⟨P.credit_lower hz e.1.le (by omega),?_,strict⟩
    unfold Leg.credit at h strict up ⊢
    omega

theorem free_initial (hz : z ∈ spare r A B C) (lo : r ≤ k) (hi : k ≤ r+3) :
    k ≤ (A.home r).card + A.prior (spare r A B C) 0 z + A.prior (B.home r) 0 z ∨
      hit (A.rank 0 z < k) = 1 := by
  by_cases q : A.rank 0 z < k
  · exact .inr (hit_yes q)
  left
  have b := P.balance lo hi (Nat.zero_le _)
  rw [A.all_high (fun _ m => hi.trans (P.first m))] at b
  have v : k ≤ A.rank 0 z := Nat.le_of_not_lt q
  have i := A.front_mono (spare r A B C) 0 v
  have x := A.front_mono (B.home r) 0 v
  rw [A.prior_eq (B.home_sub _) (mem_spare.mp hz).1,
    A.prior_eq (show spare r A B C ⊆ s from fun _ m => (mem_spare.mp m).1) (mem_spare.mp hz).1]
  omega

theorem free_charge (hz : z ∈ spare r A B C) :
    A.push z (r+1) + A.push z (r+2) + A.push z (r+3) + (r+3-(A.home r).card) ≤
      hit (A.rank 0 z < r+1) + hit (A.rank 0 z < r+2) + hit (A.rank 0 z < r+3) +
      A.prior (spare r A B C) 0 z +
      min (A.prior (B.home r) 0 z) (r+3-(A.home r).card-A.prior (spare r A B C) 0 z) +
      min (A.rev.prior (C.home r) 0 z) (r+3-(A.home r).card-A.rev.prior (spare r A B C) 0 z) +
      A.passed (spare r A B C) A.len z := by
  have h := P.free_interval hz
  rw [A.wide_card r (fun x _ => x=z)] at h
  have := P.free_initial hz (k:=r+1) (by omega) (by omega)
  have := P.free_initial hz (k:=r+2) (by omega) (by omega)
  have := P.free_initial hz (k:=r+3) (by omega) (by omega)
  unfold Leg.push
  omega

theorem free_total :
    (∑ z ∈ spare r A B C, A.push z (r+1)) + (∑ z ∈ spare r A B C, A.push z (r+2)) +
    (∑ z ∈ spare r A B C, A.push z (r+3)) +
      (spare r A B C).card * (r+3-(A.home r).card) ≤
      A.front (spare r A B C) (r+1) 0 + A.front (spare r A B C) (r+2) 0 +
      A.front (spare r A B C) (r+3) 0 + Lengths.pairs (spare r A B C).card +
      A.charge (B.home r) (spare r A B C) (r+3-(A.home r).card) +
      A.rev.charge (C.home r) (spare r A B C) (r+3-(A.home r).card) +
      A.zz (spare r A B C) := by
  have sub : spare r A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have ranks : (∑ z ∈ spare r A B C, A.prior (spare r A B C) 0 z) =
      Lengths.pairs (spare r A B C).card := by
    simpa only [Nat.sub_zero] using A.prior_sum sub 0
  have h := Rows.sum_mono (U:=spare r A B C) (fun _ m => P.free_charge m)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,ranks] at h
  simp only [Leg.charge,Leg.zz,Leg.front_sum]
  exact h

end Scene
end
end H30
