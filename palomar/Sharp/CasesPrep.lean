module

public import Sharp.BudgetEnum
public import Sharp.Mixed

@[expose] public section

/-! Carry an arbitrary rotation- and reflection-stable predicate through
the size ordering, then relate the three gains to the finite classifier. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

namespace Scene
variable (P : Scene 12 A B C)
include P

theorem sorted30 {R : Leg s → Leg s → Leg s → Prop}
    (h : R A B C)
    (rot : ∀ {D E F : Leg s}, R D E F → R E F D)
    (dual : ∀ {D E F : Leg s}, R D E F → R D.rev F.rev E.rev) :
    ∃ D E F : Leg s, Scene 12 D E F ∧ R D E F ∧
      (D.home 12).card ≤ (E.home 12).card ∧ (E.home 12).card ≤ (F.home 12).card := by
  rcases le_total (A.home 12).card (B.home 12).card with ab|ba
  · rcases le_total (B.home 12).card (C.home 12).card with bc|cb
    · exact ⟨_,_,_,P,h,ab,bc⟩
    rcases le_total (A.home 12).card (C.home 12).card with ac|ca
    · exact ⟨_,_,_,P.dual,dual h,ac,cb⟩
    · exact ⟨_,_,_,P.rot.rot,rot (rot h),ca,ab⟩
  · rcases le_total (A.home 12).card (C.home 12).card with ac|ca
    · exact ⟨_,_,_,P.rot.dual,dual (rot h),ba,ac⟩
    rcases le_total (B.home 12).card (C.home 12).card with bc|cb
    · exact ⟨_,_,_,P.rot,rot h,bc,ca⟩
    · exact ⟨_,_,_,P.rot.rot.dual,dual (rot (rot h)),cb,ba⟩

theorem vector_mem :
    A.vector (B.home 12) (spare 12 A B C) ∈
      Budget.vectors (B.home 12).card (spare 12 A B C).card := by
  have zs : spare 12 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  exact Budget.vectors_cover P.few (A.vector_length _ _)
    (A.vector_bound zs) (A.vector_mono _ zs)

theorem group_estimate (bands : 0 < (spare 12 A B C).card → Budget.Bands s)
    (ok : Budget.groupTest (B.home 12).card (A.home 12).card (C.home 12).card
      (spare 12 A B C).card (A.inside (B.home 12) 12) (C.inside (B.home 12) 12) = true) :
    earned 12 A B C ≤ Budget.estimate (B.home 12).card (A.home 12).card
      (spare 12 A B C).card (A.inside (B.home 12) 12) (C.inside (B.home 12) 12) :=
  (P.earned_pay bands).trans (Budget.groupTest_le ok P.vector_mem)

theorem total_earned : Budget.need (spare 12 A B C).card ≤
    earned 12 C A B + earned 12 A B C + earned 12 B C A := by
  have h := P.mixed_total
  have := P.few
  have z : (spare 12 A B C).card = 0 ∨ (spare 12 A B C).card = 1 ∨
      (spare 12 A B C).card = 2 := by omega
  rcases z with u|u|u <;> rw [u] at h ⊢ <;>
    simp [Budget.need,Lengths.pairs] at h ⊢ <;> omega

end Scene

namespace Budget

def Active.slack (q : Active) := q.ga + q.gb + q.gc - need q.m

/-- The gains in the numeric table include the two charges of each group.
Together with the slack they bound the individual gains in both directions. -/
structure Active.realized (q : Active) (A B C : Leg s) : Prop where
  count : (spare 12 A B C).card = q.m
  a : (A.home 12).card = q.a
  b : (B.home 12).card = q.b
  c : (C.home 12).card = q.c
  ae : C.inside (A.home 12) 12 = q.ae
  af : B.inside (A.home 12) 12 = q.af
  be : A.inside (B.home 12) 12 = q.be
  bf : C.inside (B.home 12) 12 = q.bf
  ce : B.inside (C.home 12) 12 = q.ce
  cf : A.inside (C.home 12) 12 = q.cf
  ga : earned 12 C A B ≤ q.ga
  gb : earned 12 A B C ≤ q.gb
  gc : earned 12 B C A ≤ q.gc
  reach : need q.m ≤ earned 12 C A B + earned 12 A B C + earned 12 B C A

namespace Active.realized
variable {q : Active} (v : q.realized A B C)
include v
theorem lower_a : q.ga - q.slack ≤ earned 12 C A B := by
  have := v.reach
  have := v.gb
  have := v.gc
  unfold slack
  omega

theorem lower_b : q.gb - q.slack ≤ earned 12 A B C := by
  have := v.reach
  have := v.ga
  have := v.gc
  unfold slack
  omega

theorem lower_c : q.gc - q.slack ≤ earned 12 B C A := by
  have := v.reach
  have := v.ga
  have := v.gb
  unfold slack
  omega

end Active.realized

def actual (A B C : Leg s) : Active :=
  snapshot (spare 12 A B C).card (A.home 12).card (B.home 12).card (C.home 12).card
    (C.inside (A.home 12) 12) (B.inside (A.home 12) 12)
    (A.inside (B.home 12) 12) (C.inside (B.home 12) 12)
    (B.inside (C.home 12) 12) (A.inside (C.home 12) 12)

end Budget
end
end H30
