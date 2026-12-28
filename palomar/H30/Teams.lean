module

public import Mathlib.Data.Finset.Basic

-- Adapted from jiangshengdev/halving-lines-28 (4fa7f19), H28/Teams.lean by src/derive.py
public import H30.Prefix

@[expose] public section

namespace H30
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {t k : Nat}

/-- The three groups cover all labels. -/
structure Full (A B C : Leg s) : Prop extends Packed A B C where
  total : A.team.card+B.team.card+C.team.card=27

namespace Packed
variable (P : Packed A B C)
include P

theorem teams_card : (A.team ∪ B.team ∪ C.team).card =
    A.team.card+B.team.card+C.team.card := by
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨P.rot.rot.disjoint.symm,P.rot.disjoint⟩),
    card_union_of_disjoint P.disjoint]

theorem teams_front (k t : Nat) :
    A.front (A.team ∪ B.team ∪ C.team) k t =
    A.front A.team k t + A.front B.team k t + A.front C.team k t := by
  rw [A.front_union (disjoint_union_left.mpr ⟨P.rot.rot.disjoint.symm,P.rot.disjoint⟩),
    A.front_union P.disjoint]

theorem start (hk : k ≤ 15) : A.front C.team k 0 = 0 :=
  A.all_high fun _ h => hk.trans (P.ca.first P.size h)

theorem finish (hk : k ≤ 15) : A.front B.team k A.len = 0 :=
  A.all_high fun _ h => hk.trans (P.ab.last P.size h)

theorem right_drop (hk : k ≤ 15) : A.exits B.team k = A.front B.team k 0 := by
  have h := Outward.drop P.toChain.right k
  rw [P.finish hk,Nat.zero_add] at h
  exact h.symm

theorem right_start (hx : x ∈ B.team) (hy : y ∉ B.team)
    (ht : t ≤ A.len) (r : A.R t x y) : A.start x y :=
  Outward.precedes P.toChain.right hx hy (Nat.zero_le _) ht r

theorem left_end (hx : x ∈ C.team) (hy : y ∉ C.team)
    (ht : t ≤ A.len) (r : A.R t x y) : A.finish x y := by
  apply A.rev_start.mp
  have h : A.rev.R (A.len-t) x y := by
    rw [A.rev_R (by omega),show A.len-(A.len-t) = t by omega]
    exact r
  exact Outward.precedes P.toChain.left hx hy (Nat.zero_le _) (show A.len-t ≤ A.rev.len by
    rw [A.rev_len]; omega) h

theorem u_not_v (hx : x ∈ B.team) : x ∉ C.team := disjoint_left.mp P.rot.disjoint hx

theorem v_not_u (hx : x ∈ C.team) : x ∉ B.team := disjoint_left.mp P.rot.disjoint.symm hx

end Packed

namespace Full
variable (P : Full A B C)
include P

theorem rot : Full B C A := ⟨P.toPacked.rot,by have := P.total; omega⟩
theorem dual : Full A.rev C.rev B.rev :=
  ⟨P.toPacked.dual,by simp only [Leg.rev_team];have := P.total; omega⟩

theorem cover : A.team ∪ B.team ∪ C.team = s := by
  apply eq_of_subset_of_card_le (union_subset (union_subset A.team_sub B.team_sub) C.team_sub)
  rw [P.toPacked.teams_card,P.total,P.size]

theorem sides (hx : x ∈ s) (h : x ∉ A.team) : x ∈ B.team ∨ x ∈ C.team := by
  rw [← P.cover,mem_union,mem_union] at hx
  exact hx.imp_left (fun a => a.resolve_left h)

theorem balance (lo : 12 ≤ k) (hi : k ≤ 27) (ht : t ≤ A.len) :
    A.team.card + A.front B.team k t + A.front C.team k t = k := by
  have h := P.toPacked.teams_front k t
  rw [P.cover,A.full t (by rw [P.size];exact hi),A.own_low ht lo] at h
  exact h.symm

theorem exits (lo : 12 ≤ k) (hi : k ≤ 15) : A.exits B.team k = k - A.team.card := by
  have h := P.balance lo (by omega) (Nat.zero_le _)
  rw [P.toPacked.start hi] at h
  rw [P.toPacked.right_drop hi]
  omega

end Full
end
end H30
