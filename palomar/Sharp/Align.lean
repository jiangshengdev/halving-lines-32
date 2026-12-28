module

public import Sharp.AlignAccounting
public import Sharp.AlignBand

@[expose] public section

/-! Every tight physical leg projects to a legal reservoir run, including
its two exact internal records, endpoint vectors, and mixed score.
Time reversal flips U and V, and reverses both records. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

open Align
variable {U V Z : Finset α}


namespace Leg
variable (D : Leg s)

@[simp] theorem zz_reverse (Z : Finset α) : D.rev.zz Z = D.zz Z := by
  rw [D.rev.zz_internal,D.zz_internal,D.internal_rev]

end Leg

namespace Scene
variable (P : Scene 12 A B C)
include P

theorem align_prefix (bound : A.tight) (ht : t ≤ A.len) :
    Run (palette A B C) (screen A B C 0) (screen A B C t)
      (A.trail (B.home 12) 12 t) (A.trail (C.home 12) 12 t)
      (span 0 t (A.mixedAt (B.home 12) (C.home 12) 12))
      (span 0 t (A.debit (spare 12 A B C))) (span 0 t (A.swipe (spare 12 A B C))) := by
  induction t with
  | zero => rw [span.same,span.same,span.same,A.trail_start,A.trail_start]; exact .nil
  | succ t ih =>
    have prev := ih (Nat.le_of_succ_le ht)
    rw [span.succ (Nat.zero_le _),span.succ (Nat.zero_le _),span.succ (Nat.zero_le _)]
    by_cases h : ∃ x y, A.step t x y ∧ visible (A.rank t y)
    · obtain ⟨x,y,e,g⟩ := h
      rw [P.screen_move bound e g,P.record_u e g,P.record_v e g,P.edge_gain e,
        edge_debit e g,edge_ticket e g]
      exact prev.step _ (P.legal_move bound e g)
    · obtain ⟨f,u,v,a,b,c⟩ := A.hidden bound (B.home 12) (C.home 12) (spare 12 A B C)
        ht (fun x y e g => h ⟨x,y,e,g⟩)
      rw [u,v,a,b,c,Nat.add_zero,Nat.add_zero,Nat.add_zero]
      unfold screen
      rw [f]
      exact prev

theorem aligned_words (bound : A.tight)
    (sat : 12+(spare 12 A B C).card + used 12 A B C = 14) :
    AcceptsWords (A.home 12).card (B.home 12).card (C.home 12).card
      (spare 12 A B C).card (A.zz (spare 12 A B C))
      (A.vector (B.home 12) (spare 12 A B C)) (A.rev.vector (C.home 12) (spare 12 A B C))
      (A.trail (B.home 12) 12 A.len) (A.trail (C.home 12) 12 A.len)
      (A.mixed (B.home 12) (C.home 12) 12) := by
  have h := P.align_prefix bound le_rfl
  rw [A.debit_all,← P.tight_exits sat] at h
  exact ⟨_,_,_,P.screen_start,h,P.screen_end bound,A.swipe_le _⟩

theorem aligned_back (bound : A.tight)
    (sat : 12+(spare 12 A B C).card + used 12 A B C = 14) :
    AcceptsWords (A.home 12).card (C.home 12).card (B.home 12).card
      (spare 12 A B C).card (A.zz (spare 12 A B C))
      (A.rev.vector (C.home 12) (spare 12 A B C)) (A.vector (B.home 12) (spare 12 A B C))
      (A.trail (C.home 12) 12 A.len).reverse (A.trail (B.home 12) 12 A.len).reverse
      (A.mixed (B.home 12) (C.home 12) 12) := by
  have rev : 12+(spare 12 A.rev C.rev B.rev).card + used 12 A.rev C.rev B.rev = 14 := by
    simp only [spare_dual,used,innerLow,Leg.rev_home,Leg.inside_rev] at sat ⊢
    omega
  have h := P.dual.aligned_words (A.tight_rev.mpr bound) rev
  simpa only [spare_dual,Leg.rev_home,A.zz_reverse,A.rev_rev,A.reverse_trail,
    A.mixed_reverse P.rot.disj] using h

end Scene
end
end H30
