module
public import H32.SewGates78
public import H32.Close78
public import H32.Light78
@[expose] public section

/-! The old free-label predicate quantified over arbitrary frames. Its
tight budget is impossible even without selection or projected prices. -/
namespace H30
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

theorem Frame78.low_of_shallow (P : Frame78 13 A B C) {k : Nat}
    (q : ∀ (w : Sweep s) (W : Window w.L), s.card=29 → 75 ≤ w.gates W 15 → k ≤ w.shallow 11) :
    k + total3 A B C 13 ≤ 259 := by
  have n : s.card=29 := P.size
  obtain ⟨w,W,h⟩ := P.toChain.reclose78 (by omega)
  have m : 75 ≤ total3 A B C 15 := P.middle
  have big : 147 ≤ total3 A B C 14 + total3 A B C 15 + total3 A B C 16 := P.many
  have b := q w W n (by rw [h];exact m)
  have total := w.deep_total32 W n
  rw [h,h,h,h] at total
  omega

theorem Frame78.not_tight (P : Frame78 13 A B C) :
    (spare 13 A B C).card + used 13 A B C ≤ 2 := by
  have := P.low_of_shallow (k:=247) fun w W n m => w.shallow247 W n m
  exact P.light78 (by omega)

theorem freeClosed78 : FreeClosed78 α := by
  intro u D E F P _ _ tight _ _ _
  have := P.not_tight
  omega

end
end H30
