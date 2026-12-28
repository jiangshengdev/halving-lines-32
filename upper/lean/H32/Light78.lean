module
public import H32.NotTight26
public import H32.Selected78
@[expose] public section

/-! Tie the two-window calculation back to the first trim *before*
rotating the arcs or reversing their orientation. No certificate about
a 29-label sweep needs to be assumed for unrelated abstract chains. -/
namespace H30
open Budget78
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

theorem Word.low12 (w : Sweep s) (W : Window w.L) (n : s.card = 29)
    (P : Frame78 13 (w.leg₀ W) (w.leg₁ W) (w.leg₂ W)) :
    total3 (w.leg₀ W) (w.leg₁ W) (w.leg₂ W) 13 ≤ 12 := by
  have mid := P.middle
  have many := P.many
  simp only [total3,w.all_gates,Nat.reduceAdd] at many mid ⊢
  have := w.deep_total32 W n
  have := w.shallow247 W n mid
  omega

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem light78 (small : total3 A B C 13 ≤ 12) :
    (spare 13 A B C).card + used 13 A B C ≤ 2 := by
  unfold total3 at small
  have := P.population
  have := P.low_charge
  have := P.rot.low_charge
  have := P.rot.rot.low_charge
  unfold used innerLow
  omega

theorem sorted_light78 (small : total3 A B C 13 ≤ 12) :
    ∃ D E F : Leg s, Frame78 13 D E F ∧
      (D.home 13).card ≤ (E.home 13).card ∧ (E.home 13).card ≤ (F.home 13).card ∧
      total3 D E F 13 ≤ 12 := by
  rcases le_total (A.home 13).card (B.home 13).card with ab|ba
  · rcases le_total (B.home 13).card (C.home 13).card with bc|cb
    · exact ⟨_,_,_,P,ab,bc,small⟩
    rcases le_total (A.home 13).card (C.home 13).card with ac|ca
    · refine ⟨_,_,_,P.dual,ac,cb,?_⟩
      simp only [total3,Leg.gate_rev] at small ⊢
      omega
    · refine ⟨_,_,_,P.rot.rot,ca,ab,?_⟩
      unfold total3 at small ⊢
      omega
  · rcases le_total (A.home 13).card (C.home 13).card with ac|ca
    · refine ⟨_,_,_,P.rot.dual,ba,ac,?_⟩
      simp only [total3,Leg.gate_rev] at small ⊢
      omega
    rcases le_total (B.home 13).card (C.home 13).card with bc|cb
    · refine ⟨_,_,_,P.rot,bc,ca,?_⟩
      unfold total3 at small ⊢
      omega
    · refine ⟨_,_,_,P.rot.rot.dual,cb,ba,?_⟩
      simp only [total3,Leg.gate_rev] at small ⊢
      omega

theorem no_listed78 (small : total3 A B C 13 ≤ 12)
    (left : (record78 A B C).residual ∈ listed (spare 13 A B C).card) : False := by
  have h := (Budget78.tight P.few left).2
  have b := P.light78 small
  unfold used innerLow at b
  unfold record78 at h
  dsimp only at h
  omega

end Frame78

theorem Word.thin78 (w : Sweep s) (n : s.card = 32) (ub : H32.Retain.Thirty α)
    (high : 78 ≤ w.count (fun g => g=16)) :
    ∃ (T : Trim w) (D E F : Leg T.core), Frame78 13 D E F ∧
      (D.home 13).card ≤ (E.home 13).card ∧ (E.home 13).card ≤ (F.home 13).card ∧
      total3 D E F 13 ≤ 12 ∧ (spare 13 D E F).card + used 13 D E F ≤ 2 := by
  obtain ⟨T,p⟩ := w.frame78 n ub high
  have q := T.inner.low12 T.W (by rw [T.size,n]) p
  obtain ⟨D,E,F,h,l,r,t⟩ := p.sorted_light78 q
  exact ⟨T,D,E,F,h,l,r,t,h.light78 t⟩

end
end H30
