module
public import H32.Crossing78
@[expose] public section

/-! A common arc with background 13 cannot have both outward vectors
bounded by 2 when there are exactly two free labels. The proof uses only
the first gap, even with surplus neighbors on the arc. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s U : Finset α} {A B C : Leg s}

theorem Leg.seen_rev78 (D : Leg s) (sub : U ⊆ s) :
    D.rev.seen78 U D.rev.len = D.seen78 U D.len := by
  ext i
  rw [D.rev.seen78_final sub,D.seen78_final sub,D.rev_cell sub]

theorem win_rev78 (A B C : Leg s) : win78 A.rev C.rev B.rev = win78 B C A := by
  unfold win78 earned score78 costs78
  rw [spare_dual,spare_rot 13 A B C]
  simp only [Nat.reduceAdd,Leg.rev_home,Leg.area_rev,Leg.inside_rev,Leg.rev_rev,
    A.seen_rev78 (C.home_sub 13),B.seen_rev78 (C.home_sub 13)]
  omega

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem short78 (a : (A.home 13).card = 13) :
    A.front (B.home 13) 14 0 ≤ 1 ∧
    A.front (B.home 13) 15 0 ≤ A.front (B.home 13) 14 0 + 1 ∧
    A.front (B.home 13) 14 0 ≤ A.gate 14 := by
  have := P.balance (k:=14) (by decide) (by decide) (Nat.zero_le _)
  have := P.balance (k:=15) (by decide) (by decide) (Nat.zero_le _)
  have := A.front_mono (C.home 13) 0 (show 14 ≤ 15 by decide)
  have := A.front_mono (spare 13 A B C) 0 (show 14 ≤ 15 by decide)
  have ex := Outward.drop P.right 14
  rw [A.all_high (fun _ m => (show 14 ≤ 13+3 by decide).trans (P.last m))] at ex
  have := P.split_gate (k:=14) (by decide)
  omega

theorem narrow_conflict78 (m : (spare 13 A B C).card = 2)
    (a : (A.home 13).card = 13) (l : Narrow78 A B C) (r : Narrow78 A.rev C.rev B.rev) :
    False := by
  have p := P.short78 a
  have q := P.dual.short78 a
  simp only [Leg.rev_front_start,Leg.rev_home,Leg.gate_rev] at q
  have l1 := l.inside
  have r1 := r.inside
  simp only [Leg.rev_home,Leg.inside_rev] at r1
  have h := P.central_bound78 m
  have gap := P.high.1.1
  have one : 0 < A.inside (B.home 13) 15 := by omega
  have none : A.across78 (B.home 13) (C.home 13) 15 = 0 := by omega
  obtain ⟨t,x,y,e,hx,hy,g⟩ := A.mass_pos.mp one
  have hit := l.at_hit P.right e hx hy g
  have first : A.front (C.home 13) 15 0 = 0 :=
    A.all_high fun _ hy => (show 15 ≤ 13+3 by decide).trans (P.first hy)
  have empty := A.entrance78 (B.home_sub _) p.1 P.right e.1.le hit.2 first none P.rot.disj
  have := A.front_mono (C.home 13) t (show 14 ≤ 15 by decide)
  have := A.split_front78 (B.home 13) (C.home 13) 14 e.1.le
  omega

/-- The only non-tight tuple surviving the initial prices reduces to
one bound on the large group. The left and right estimates for seven
labels, including the endpoint conditions, need no finite check. -/
theorem seven78 (m : (spare 13 A B C).card = 2)
    (a : (A.home 13).card = 13) (b : (B.home 13).card = 7) (c : (C.home 13).card = 7)
    (l : C.inside (B.home 13) 13 = 0) (r : B.inside (C.home 13) 13 = 0)
    (large : win78 C A B ≤ 73) : False := by
  have x := P.win_row78
  have y := P.rot.win_row78
  have q := P.low_impossible
  have left : A.inside (B.home 13) 13 = 0 := (q a).1
  have right : A.inside (C.home 13) 13 = 0 := (q a).2
  rw [a,b,c,m,l,left] at x
  rw [spare_rot 13 A B C,a,b,c,m,r,right] at y
  change win78 A B C ≤ 29 at x
  change win78 B C A ≤ 29 at y
  have req := P.need78
  unfold Budget78.Case.need record78 at req
  dsimp only at req
  rw [m] at req
  change 131 ≤ _ at req
  have mm : (spare 13 A.rev C.rev B.rev).card = 2 := by rw [spare_dual,m]
  apply P.narrow_conflict78 m a
  · exact P.narrow78 m a (P.two_ranks78 m a b l (by omega))
  · apply P.dual.narrow78 mm a
    apply P.dual.two_ranks78 mm a c
    · simpa only [Leg.rev_home,Leg.inside_rev] using r
    · rw [win_rev78]; omega

end Frame78
end
end H30
