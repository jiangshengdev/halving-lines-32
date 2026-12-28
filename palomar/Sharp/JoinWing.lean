module

public import Sharp.JoinGain
public import Sharp.JoinNumbers
public import Sharp.Align

@[expose] public section

/-! Apply the small-group computation to either one of the two arcs
shared with the largest group, with its actual endpoint vector. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

open Join H30.Finite

theorem earned_swap (A B C : Leg s) :
    earned 12 C.rev B.rev A.rev = earned 12 A B C := by
  unfold earned
  rw [spare_dual,spare_rot,spare_rot]
  simp only [Leg.rev_home,Leg.area_rev,Leg.rev_rev]
  omega

namespace Scene
variable (P : Scene 12 A B C)
include P

theorem earned_vector :
    earned 12 A B C =
      A.area (B.home 12) 12 + C.area (B.home 12) 12 +
      Budget.charge (A.vector (B.home 12) (spare 12 A B C)) (15-(A.home 12).card) +
      Budget.charge (Budget.bar (B.home 12).card
        (A.vector (B.home 12) (spare 12 A B C))) (15-(C.home 12).card) := by
  have sub : spare 12 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  rw [earned,A.charge_vector _ sub,C.rev.charge_vector _ sub,P.second_vector]

theorem side_available (flipped : Bool) (bands : Budget.Bands s)
    (large : (C.home 12).card = 12) (low : C.inside (B.home 12) 12 = 0) :
    A.area (B.home 12) 12 + C.area (B.home 12) 12 ≤
      available flipped (B.home 12).card (A.home 12).card (A.inside (B.home 12) 12)
        (A.vector (B.home 12) (spare 12 A B C)) := by
  cases flipped
  · have h := P.internal_cap fun _ => bands
    rw [large,low] at h
    exact h
  · have h := P.rot.rot.dual.internal_cap fun _ => bands
    rw [spare_dual,spare_rot,spare_rot] at h
    simp only [Leg.rev_home,Leg.area_rev,Leg.inside_rev,large,low,P.second_vector] at h
    rw [Nat.add_comm]
    exact h

theorem ticket_lt (pos : 0 < (spare 12 A B C).card) :
    A.zz (spare 12 A B C) < (spare 12 A B C).card := by
  have sub : spare 12 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have z := P.toChain.zz_total sub
  have := P.few
  rcases (show (spare 12 A B C).card = 1 ∨ (spare 12 A B C).card = 2 by omega) with h|h <;>
    rw [h] at z ⊢ <;> simp [Lengths.pairs] at z <;> omega

theorem wing {flipped : Bool} {gain : Nat}
    (small : smallOK) (aligned : selectedOK) (bands : Budget.Bands s)
    (large : (C.home 12).card = 12) (low : C.inside (B.home 12) 12 = 0)
    (pos : 0 < (spare 12 A B C).card) (bound : A.tight)
    (sat : 12 + (spare 12 A B C).card + used 12 A B C = 14)
    (ok : lookupOK flipped (spare 12 A B C).card (B.home 12).card (A.home 12).card
      (A.inside (B.home 12) 12) gain = true)
    (enough : gain ≤ earned 12 A B C) :
    A.area (B.home 12) 12 + C.area (B.home 12) 12 + A.mixed (B.home 12) (C.home 12) 12 +
      C.rev.charge (B.home 12) (spare 12 A B C) (15-(C.home 12).card) +
      (spare 12 A B C).card * (15-(A.home 12).card) ≤
    target (B.home 12).card (A.inside (B.home 12) 12) (spare 12 A B C).card
      (A.rev.vector (C.home 12) (spare 12 A B C)) +
    base (A.home 12).card (spare 12 A B C).card (A.zz (spare 12 A B C)) +
    A.rev.charge (C.home 12) (spare 12 A B C) (15-(A.home 12).card) := by
  obtain ⟨hs,p⟩ := P.sorted_profile
  have sub : spare 12 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have y := P.dual.vector_mem
  simp only [spare_dual,Leg.rev_home,large] at y
  have path := p.path
  rw [large] at path
  have caps := p.caps
  rw [P.second_vector,large] at caps
  have run := P.aligned_words bound sat
  rw [large,← p.script_left] at run
  have mixed := P.mixed_bound
  rw [A.charge_vector _ sub,A.rev.charge_vector _ sub] at mixed
  have hi := P.side_available flipped bands large low
  rw [← p.area] at hi
  rw [P.earned_vector,large,← p.area] at enough
  simp only [Nat.reduceSub,Nat.reduceAdd] at enough mixed
  have v := small_gain adjustment_checked small aligned ok (A.vector_length _ _)
    P.vector_mem y (P.ticket_lt pos) path caps p.low_left (p.low_right.trans low)
    (by unfold fromGain; rw [Nat.sub_le_iff_le_add,Nat.sub_le_iff_le_add]; omega) hi run (by unfold base; omega)
  rw [C.rev.charge_vector _ sub,A.rev.charge_vector _ sub,P.second_vector,large,← p.area]
  exact v

theorem last_group (final : terminalOK) (bands : Budget.Bands s) (ha : A.tight) (hc : C.tight) :
    earned 12 A B C ≤
      finish (B.home 12).card (A.home 12).card (C.home 12).card
        (A.inside (B.home 12) 12) (C.inside (B.home 12) 12)
        (A.vector (B.home 12) (spare 12 A B C)) +
      Budget.charge (A.vector (B.home 12) (spare 12 A B C)) (15-(A.home 12).card) +
      Budget.charge (Budget.bar (B.home 12).card
        (A.vector (B.home 12) (spare 12 A B C))) (15-(C.home 12).card) := by
  obtain ⟨hs,p⟩ := P.sorted_profile
  have caps := p.caps
  rw [P.second_vector] at caps
  have hi := P.internal_cap fun _ => bands
  rw [← p.area] at hi
  rw [P.earned_vector,← p.area]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (finish_le final p.path caps p.low_left p.low_right (p.strict P ha hc) hi) _) _

end Scene
end
end H30
