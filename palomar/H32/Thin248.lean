module
public import H32.Close78
@[expose] public section

/-! Tie the two-window calculation back to the first trim *before*
rotating the arcs or reversing their orientation. No certificate about
a 29-label sweep needs to be assumed for unrelated abstract chains. -/
namespace H30
open Budget78
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

def Bound248 (α : Type) : Prop :=
  ∀ {u : Finset α} (w : Sweep u) (W : Window w.L), u.card = 29 →
    75 ≤ w.gates W 15 → 248 ≤ w.shallow 11

theorem Word.low11 (bound : Bound248 α) (w : Sweep s) (W : Window w.L) (n : s.card = 29)
    (P : Frame78 13 (w.leg₀ W) (w.leg₁ W) (w.leg₂ W)) :
    total3 (w.leg₀ W) (w.leg₁ W) (w.leg₂ W) 13 ≤ 11 := by
  have mid := P.middle
  have many := P.many
  simp only [total3,w.all_gates,Nat.reduceAdd] at many mid ⊢
  have := w.deep_total32 W n
  have := bound w W n mid
  omega

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem light248 (small : total3 A B C 13 ≤ 11) :
    (spare 13 A B C).card + used 13 A B C ≤ 1 := by
  unfold total3 at small
  have := P.population
  have := P.low_charge
  have := P.rot.low_charge
  have := P.rot.rot.low_charge
  unfold used innerLow
  omega

theorem sorted_light248 (small : total3 A B C 13 ≤ 11) :
    ∃ D E F : Leg s, Frame78 13 D E F ∧
      (D.home 13).card ≤ (E.home 13).card ∧ (E.home 13).card ≤ (F.home 13).card ∧
      total3 D E F 13 ≤ 11 := by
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

end Frame78

theorem Word.thin248 (bound : Bound248 α) (w : Sweep s) (n : s.card = 32) (ub : H32.Retain.Thirty α)
    (high : 78 ≤ w.count (fun g => g=16)) :
    ∃ (T : Trim w) (D E F : Leg T.core), Frame78 13 D E F ∧
      (D.home 13).card ≤ (E.home 13).card ∧ (E.home 13).card ≤ (F.home 13).card ∧
      total3 D E F 13 ≤ 11 ∧ (spare 13 D E F).card + used 13 D E F ≤ 1 := by
  obtain ⟨T,p⟩ := w.frame78 n ub high
  have q := T.inner.low11 bound T.W (by rw [T.size,n]) p
  obtain ⟨D,E,F,h,l,r,t⟩ := p.sorted_light248 q
  exact ⟨T,D,E,F,h,l,r,t,h.light248 t⟩

end
end H30
