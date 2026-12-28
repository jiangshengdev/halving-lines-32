module

public import Sharp.JoinWing

@[expose] public section

/-! Add the two corrected small-group bounds and the ordinary mixed
bound for the arc with 12 residents. The two other-side charges of the
small groups cancel. The large group's two charges remain in its gain. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

open Join

namespace Scene
variable (P : Scene 12 A B C)
include P

theorem pair_gain {ga gb : Nat}
    (small : smallOK) (aligned : selectedOK) (bands : Budget.Bands s)
    (large : (C.home 12).card = 12)
    (a0 : C.inside (A.home 12) 12 = 0) (b0 : C.inside (B.home 12) 12 = 0)
    (pos : 0 < (spare 12 A B C).card) (ta : A.tight) (tb : B.tight)
    (sat : 12 + (spare 12 A B C).card + used 12 A B C = 14)
    (lookA : lookupOK true (spare 12 A B C).card (A.home 12).card (B.home 12).card
      (B.inside (A.home 12) 12) ga = true)
    (lookB : lookupOK false (spare 12 A B C).card (B.home 12).card (A.home 12).card
      (A.inside (B.home 12) 12) gb = true)
    (lowA : ga ≤ earned 12 C A B) (lowB : gb ≤ earned 12 A B C) :
    Budget.need (spare 12 A B C).card ≤ earned 12 B C A +
      target (A.home 12).card (B.inside (A.home 12) 12) (spare 12 A B C).card
        (B.vector (C.home 12) (spare 12 A B C)) +
      target (B.home 12).card (A.inside (B.home 12) 12) (spare 12 A B C).card
        (A.rev.vector (C.home 12) (spare 12 A B C)) := by
  have wingA := P.rot.dual.wing (flipped:=true) (gain:=ga) small aligned bands large
    (by rw [Leg.rev_home,Leg.inside_rev];exact a0)
    (by rw [spare_dual,spare_rot];exact pos) (B.tight_rev.mpr tb)
    (by rw [spare_dual,spare_rot]
        simp only [used,innerLow,Leg.rev_home,Leg.inside_rev] at sat ⊢
        omega)
    (by rw [spare_dual,spare_rot,Leg.rev_home,Leg.rev_home,Leg.inside_rev]; exact lookA)
    (by rw [earned_swap]; exact lowA)
  have wingB := P.wing small aligned bands large b0 pos ta sat lookB lowB
  rw [spare_dual,spare_rot] at wingA
  simp only [Leg.rev_home,Leg.area_rev,Leg.inside_rev,Leg.rev_rev,Leg.zz_reverse,
    B.mixed_reverse P.rot.rot.disj] at wingA
  have corner := P.rot.rot.mixed_bound
  rw [spare_rot,spare_rot] at corner
  have total : 133 ≤ A.volume 12 + B.volume 12 + C.volume 12 := by
    have h := P.many
    unfold total3 at h
    simp only [Leg.volume,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at h ⊢
    omega
  rw [P.mixed_volume,P.rot.mixed_volume,P.rot.rot.mixed_volume] at total
  have sub : spare 12 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have zz := P.toChain.zz_total sub
  have a := P.cap
  have b := P.rot.cap
  have n := P.population
  have := P.few
  unfold earned
  rw [spare_rot 12 A B C]
  unfold base at wingA wingB
  simp only [Nat.reduceAdd] at wingA wingB corner n ⊢
  rcases (show (spare 12 A B C).card = 1 ∨ (spare 12 A B C).card = 2 by omega) with h|h <;>
    rw [h] at wingA wingB corner zz n ⊢ <;>
    simp [Budget.need,Lengths.pairs] at wingA wingB corner zz n ⊢ <;> omega

end Scene
end
end H30
