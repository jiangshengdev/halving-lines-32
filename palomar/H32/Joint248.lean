module
public import H32.Select248
@[expose] public section

/-! Close all three ordered sizes. On (8,10,11), the two shifted weights
and the analytic 8-row bound add to 98, while the target is 99. -/
namespace H30
open H30.Budget78
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem no_asymmetric248 (ten : Dry.WCap 10 10 7 33) (eleven : Dry.WCap 11 9 7 41)
    (m : (spare 13 A B C).card=0) (a : (A.home 13).card=8)
    (b : (B.home 13).card=10) (c : (C.home 13).card=11) (left : win78 C A B ≤ 24) :
    False := by
  have middle : win78 A B C ≤ 33 := by
    rw [← win_rev78 C A B]
    apply P.rot.rot.dual.limit78
    rw [spare_dual,spare_rot 13 B C A,spare_rot 13 A B C]
    simp only [Leg.rev_home,a,b,c,m]
    exact use_weight78 (by decide) (by decide) ten
  have right : win78 B C A ≤ 41 := by
    apply P.rot.limit78
    rw [spare_rot 13 A B C,m,a,b,c]
    exact use_weight78 (by decide) (by decide) eleven
  have goal := P.need78
  simp only [Case.need,record78,m] at goal
  omega

theorem no_three248 (dry : DryClosed78)
    (ten : Dry.WCap 10 10 7 33) (eleven : Dry.WCap 11 9 7 41)
    (l : (A.home 13).card ≤ (B.home 13).card) (r : (B.home 13).card ≤ (C.home 13).card)
    (few : (spare 13 A B C).card + used 13 A B C ≤ 1) : False := by
  obtain ⟨m,sz⟩ := P.triple248 l r few
  rcases sz with ⟨a,b,c,w⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact P.no_asymmetric248 ten eleven m a b c w
  · obtain ⟨x,y,z,q⟩ := P.dry_cycle78 m (by omega) (by omega) (by omega)
    rw [a,b,c] at q
    exact dry.1 q
  · obtain ⟨x,y,z,q⟩ := P.dry_cycle78 m (by omega) (by omega) (by omega)
    rw [a,b,c] at q
    exact dry.2 q

end Frame78

theorem Word.upper77_of_248 (ub : H32.Retain.Thirty α) (bound : Bound248 α)
    (dry : DryClosed78) (ten : Dry.WCap 10 10 7 33) (eleven : Dry.WCap 11 9 7 41)
    (w : Sweep s) (n : s.card = 32) : w.count (fun g => g=16) ≤ 77 := by
  by_contra! high
  obtain ⟨T,A,B,C,P,l,r,_,few⟩ := w.thin248 bound n ub high
  exact P.no_three248 dry ten eleven l r few

end
end H30
