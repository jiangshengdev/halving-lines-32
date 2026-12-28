module

public import Sharp.AlignState

@[expose] public section

/-! The vector determines exactly the free population at every initial
prefix of lengths 12 to 15. At the end of a tight leg, swapping colors
and reversing time recovers the same endpoint test. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

open Align
variable {U V Z : Finset α}


namespace Leg
variable (D : Leg s)

theorem reverse_sight (us : U ⊆ s) (vs : V ⊆ s) (d : Disjoint U V) (k : Nat) :
    D.rev.sight V U 0 k = (D.sight U V D.len k).flip := by
  have apart : D.holds U k D.len → ¬D.holds V k D.len := by
    rintro ⟨u,hu,p⟩ ⟨v,hv,q⟩
    have h : u=v := D.rank_inj _ (us hu) (vs hv) (p.trans q.symm)
    exact disjoint_left.mp d (h ▸ hu) hv
  have back (X : Finset α) : D.rev.holds X k 0 ↔ D.holds X k D.len := by
    simp only [holds,D.rev_rank (Nat.zero_le _),Nat.sub_zero]
  simp only [sight,back]
  split_ifs <;> first | rfl | exact False.elim (apart (by assumption) (by assumption))

end Leg

namespace Scene
variable (P : Scene 12 A B C)
include P

theorem initial_free (hx : x ∈ spare 12 A B C) (lo : 12 ≤ k) (hi : k ≤ 15) :
    A.rank 0 x < k ↔
    (A.home 12).card + A.prior (spare 12 A B C) 0 x + A.prior (B.home 12) 0 x < k := by
  constructor
  · intro lt
    have sub : spare 12 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
    have z := A.front_mono (spare 12 A B C) 0 lt
    rw [A.inc_front sub hx _ rfl,← A.prior_eq sub (sub hx)] at z
    have u := A.front_mono (B.home 12) 0 lt.le
    rw [← A.prior_eq (B.home_sub _) (sub hx)] at u
    have := P.balance lo hi (Nat.zero_le _)
    omega
  · intro p
    exact hit_iff.mp ((P.free_initial hx lo hi).resolve_left (Nat.not_le_of_lt p))

theorem initial_tally (lo : 12 ≤ k) (hi : k ≤ 15) :
    A.front (spare 12 A B C) k 0 =
    Budget.scan (fun i =>
      if (A.home 12).card + i + ((A.vector (B.home 12) (spare 12 A B C))[i]?).getD 0 < k
      then 1 else 0) (A.vector (B.home 12) (spare 12 A B C)).length := by
  have sub : spare 12 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  rw [A.front_sum,Budget.scan_eq,A.vector_length,← A.prior_image sub 0,
    sum_image (A.prior_inj sub 0)]
  apply sum_congr rfl
  intro x m
  rw [A.vector_get _ m sub,hit_ext (P.initial_free m lo hi)]
  simp only [hit,Option.getD_some]
  split <;> simp

theorem initial_cut (lo : 12 ≤ k) (hi : k ≤ 15) :
    (screen A B C 0).cut k = initialCount (A.home 12).card
      (A.vector (B.home 12) (spare 12 A B C)) k := by
  have sum := P.balance lo hi (Nat.zero_le _)
  have zero := A.all_high (t:=0) (U:=C.home 12) (k:=k) (fun _ m => hi.trans (P.first m))
  rw [P.cut_eq (Nat.zero_le _) lo (by omega),initialCount]
  rw [← P.initial_tally lo hi]
  simp only [Leg.colors,Count.mk.injEq,true_and]
  omega

theorem screen_start :
    startOK (A.home 12).card (palette A B C)
      (A.vector (B.home 12) (spare 12 A B C)) (screen A B C 0) = true := by
  have z : (screen A B C 0).after14 = false := decide_eq_false A.lock_start
  simp only [startOK,z,Bool.not_false,P.initial_cut (k:=12) (by decide) (by decide),
    P.initial_cut (k:=13) (by decide) (by decide),P.initial_cut (k:=14) (by decide) (by decide),
    P.initial_cut (k:=15) (by decide) (by decide),P.cut_eq (Nat.zero_le _) (k:=16) (by decide) le_rfl,
    beq_self_eq_true,true_and,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨card_filter_le _ _,card_filter_le _ _⟩,card_filter_le _ _⟩

theorem screen_reverse (bound : A.tight) :
    screen A.rev C.rev B.rev 0 = (screen A B C A.len).flip := by
  apply Frame.equal
  · simp only [screen,Leg.view,Frame.flip,Leg.colors,Count.flip,Leg.rev_home,spare_dual,
      Leg.rev_front_start]
  · exact A.reverse_sight (B.home_sub _) (C.home_sub _) P.rot.disj _
  · exact A.reverse_sight (B.home_sub _) (C.home_sub _) P.rot.disj _
  · exact A.reverse_sight (B.home_sub _) (C.home_sub _) P.rot.disj _
  · exact A.reverse_sight (B.home_sub _) (C.home_sub _) P.rot.disj _
  · simp only [screen,Leg.view,Frame.flip,decide_eq_false A.rev.lock_start,
      decide_eq_true (A.lock_end bound),Bool.not_true]

theorem screen_end (bound : A.tight) :
    startOK (A.home 12).card (palette A B C).flip
      (A.rev.vector (C.home 12) (spare 12 A B C)) (screen A B C A.len).flip = true := by
  have h := P.dual.screen_start
  rw [P.screen_reverse bound] at h
  simpa only [palette,Leg.rev_home,Count.flip,spare_dual] using h

end Scene
end
end H30
