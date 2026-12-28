module

-- Adapted from jiangshengdev/halving-lines-28 (4fa7f19), H28/Ordinal.lean by src/derive.py
public import H30.Assignment
public import H30.Prior
public import H30.GateSplit

@[expose] public section

/-!
No blocked-permutation optimization is needed for the coarse cases. Charge
high-index non-hits to their column and use the small number of such columns
to keep each row within its allowance. The row excesses cancel between sides.
-/
namespace H30
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C D E : Leg s} {U : Finset α}
variable {M N : Finset (α × α)} {x y z : α} {S T b c : Nat}

def SideCost (D : Leg s) (U : Finset α) (M N : Finset (α × α)) (T S b : Nat) :=
  D.tri U + (∑ x ∈ U, (Rows.row M x - T)) + Lengths.pairs (U.card-S) ≤
    M.card + (∑ y ∈ U, (Rows.row N y - S)) + b

namespace Share
variable (h : Share D U M N)
include h

theorem total (sub : U ⊆ s) : M.card + N.card = Lengths.pairs U.card := by
  have eq : (∑ y ∈ U, (Rows.col M y + Rows.row N y)) = ∑ y ∈ U, D.prior U 0 y :=
    sum_congr rfl fun y hy => h.partition y hy
  rw [sum_add_distrib,Rows.sum_col h.sub,Rows.sum_row h.opp] at eq
  rw [eq]
  simpa only [Nat.sub_zero] using D.prior_sum sub 0

theorem count_le (y : α) (hy : y ∈ U) :
    Rows.col (D.swaps U band) y + Rows.row N y ≤ D.prior U 0 y := by
  rw [← h.partition y hy]
  exact Nat.add_le_add_right (card_le_card (filter_subset_filter _ h.covers)) _

theorem charge (sub : U ⊆ s) (o : Outward D U)
    (bonus : α → Nat) (allow : 3 + D.inside U 12 + (U.card-(S+1)) ≤ T)
    (columns : ∀ y ∈ U, Rows.col (D.swaps U band) y + min S (Rows.row N y) ≤ S + bonus y)
    (extra : ∑ y ∈ U, bonus y ≤ b) : SideCost D U M N T S b := by
  have hT : 3 + D.inside U 12 + (U.filter fun y => S < D.prior U 0 y).card ≤ T := by
    rw [D.prior_high sub];exact allow
  have p := Rows.bound U M (D.swaps U band) (Rows.row N) (D.prior U 0) bonus
    (3+D.inside U 12) T S h.sub h.covers h.partition (fun x _ => D.row_cap sub o x) columns hT
  rw [D.prior_sum sub,← D.internal_card] at p
  exact p.trans (Nat.add_le_add_left extra _)

theorem combine (sub : U ⊆ s) (one : SideCost D U M N T S b) (two : SideCost E U N M S T c) :
    D.tri U + E.tri U ≤ Lengths.pairs U.card - Lengths.pairs (U.card-T) -
      Lengths.pairs (U.card-S) + b + c := by
  have p := h.total sub
  unfold SideCost at one two
  omega

end Share

namespace Full
variable (P : Full A B C)
include P

theorem side (h : Share A B.team M N) (lo : 15-A.team.card ≤ S)
    (allow : 3 + A.inside B.team 12 + (B.team.card-(S+1)) ≤ T) :
    SideCost A B.team M N T S 0 := by
  apply h.charge B.team_sub P.toChain.right (fun _ => 0) allow _ (by simp)
  intro y hy
  rcases h.col_witness y with no|⟨t,x,e,⟨l,r⟩,num⟩
  · omega
  have eq := P.balance (show 12 ≤ A.rank t y by omega) (by omega) e.1.le
  rw [A.prior_eq B.team_sub (B.team_sub hy)] at num
  omega

theorem limit : A.tri B.team + C.tri B.team ≤
    Lengths.cap B.team.card A.team.card C.team.card := by
  obtain ⟨M,N,h,k⟩ := P.toChain.assign B.team
  let T := 15-C.team.card
  let S := 15-A.team.card
  have a := P.total
  have b := P.small_total
  have c := P.toPacked.cap
  have d := P.rot.rot.toPacked.cap
  have first : SideCost A B.team M N T S 0 :=
    P.side h le_rfl (by unfold S T; omega)
  have second : SideCost C.rev B.team N M S T 0 := by
    apply P.rot.rot.dual.side k
    · exact le_rfl
    · simp only [Leg.rev_team,Leg.inside_rev]
      unfold S T
      omega
  have result := h.combine B.team_sub first second
  simp only [C.tri_rev,Nat.add_zero] at result
  exact result

theorem final_lengths :
    A.team.card = 9 ∧ B.team.card = 9 ∧ C.team.card = 9 := by
  apply Lengths.balanced P.toPacked.cap P.rot.toPacked.cap P.rot.rot.toPacked.cap P.total
  have := P.limit
  have := P.rot.limit
  have := P.rot.rot.limit
  have := P.tri_total
  omega

end Full
end
end H30
