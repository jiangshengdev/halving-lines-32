module
public import H32.Task248
public import H32.NotTight26
public import H32.FinishMore26
public import H32.PricesMore26
@[expose] public section

namespace H30
open Chip

theorem Word.shallow248 {α : Type} {s : Finset α} (w : Sweep s) (W : Window w.L)
    (n : s.card=29) (high : 75 ≤ w.gates W 15) : 248 ≤ w.shallow 11 :=
  w.shallow248_of_checks W n high prices26 ends26 more26 allMore26

end H30
