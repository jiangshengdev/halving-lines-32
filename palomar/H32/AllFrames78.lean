module
public import H32.ClosedFree78
public import H32.Joint248
@[expose] public section

/-! An independent interface for the original abstract chain model. In this
argument there is no need to assume that the frame was obtained by deletion
from a 32-label sweep. -/
namespace H30
variable {α : Type} {s : Finset α} {A B C : Leg s}

theorem Frame78.contradiction248 (P : Frame78 13 A B C) (bound : Bound248 α)
    (dry : DryClosed78) (ten : Dry.WCap 10 10 7 33) (eleven : Dry.WCap 11 9 7 41) :
    False := by
  have := P.low_of_shallow (k:=248) fun w W n m => bound w W n m
  obtain ⟨D,E,F,p,l,r,t⟩ := P.sorted_light248 (by omega)
  exact p.no_three248 dry ten eleven l r (p.light248 t)

end H30
