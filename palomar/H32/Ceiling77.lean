module
public import H32.Bound248
public import H32.Bridge248
public import H32.Balanced78
public import H32.Supplement248
@[expose] public section

/-! The 32-label argument uses two shared theorems from Sharp. All
additional inputs of the two trims are discharged in this module. -/
namespace H30
variable {α : Type} {s : Finset α}

theorem bound248 : Bound248 α := fun w W n h => w.shallow248 W n h

theorem Word.upper77_of_sharp (ub : H32.Retain.Thirty α) (ten : Dry.WCap 10 10 7 33)
    (w : Sweep s) (n : s.card=32) : w.count (fun g => g=16) ≤ 77 :=
  upper77_of_248 ub bound248 Dry.closed78 ten Cert.Left11.bound w n

end H30
