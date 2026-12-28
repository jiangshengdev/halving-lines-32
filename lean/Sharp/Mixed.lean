module

public import Sharp.MixedFree

@[expose] public section

/-! The mixed-event inequality on one leg and on all three. Terms subtracted
in the integer formula appear on the opposite side, so the inequalities use
ordinary natural numbers without truncating any deficits. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}


namespace Scene
variable (P : Scene r A B C)
include P

theorem mixed_arc :
    A.volume r + (spare r A B C).card * (r+3-(A.home r).card) ≤
      A.area (B.home r) r + A.area (C.home r) r +
      3*(r+2-(A.home r).card) + Lengths.pairs (spare r A B C).card +
      A.charge (B.home r) (spare r A B C) (r+3-(A.home r).card) +
      A.rev.charge (C.home r) (spare r A B C) (r+3-(A.home r).card) +
      A.zz (spare r A B C) := by
  have := P.cap
  have := P.drop (k:=r+1) (by omega) (by omega)
  have := P.drop (k:=r+2) (by omega) (by omega)
  have := P.drop (k:=r+3) (by omega) (by omega)
  have := P.free_total
  unfold Leg.volume
  rw [A.area_eq,A.area_eq,P.split_gate (by omega),P.split_gate (by omega),P.split_gate (by omega)]
  omega

theorem mixed_total :
    16*r-59 + (spare r A B C).card*(r+6+(spare r A B C).card) ≤
      earned r A B C + earned r B C A + earned r C A B +
      3*(r+3+(spare r A B C).card) + 4*Lengths.pairs (spare r A B C).card := by
  have sub : spare r A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have := P.toChain.zz_total sub
  have := P.cap
  have := P.rot.cap
  have := P.rot.rot.cap
  have := P.population
  have dims : r+6+(spare r A B C).card =
      (r+3-(A.home r).card) + (r+3-(B.home r).card) + (r+3-(C.home r).card) := by omega
  have a := P.mixed_arc
  have b := P.rot.mixed_arc
  have c := P.rot.rot.mixed_arc
  have n : 16*r-59 ≤ A.volume r + B.volume r + C.volume r := by
    have h := P.many
    unfold total3 at h
    unfold Leg.volume
    omega
  rw [dims,Nat.mul_add,Nat.mul_add]
  unfold earned
  rw [spare_rot r B C A,spare_rot r A B C] at c ⊢
  rw [spare_rot r A B C] at b
  omega

end Scene
end
end H30
