module
public import H32.Prices26
public import H32.Force26
public import H32.Last26All
public import H32.Last26A0
public import H32.Last26A1
public import H32.Last26B0
public import H32.Last26B1
public import H32.Last26C0
public import H32.Last26C1
@[expose] public section

namespace H30
open Chip

theorem Chip.ends26 : Ends := ⟨lastAll,lastA0,lastA1,lastB0,lastB1,lastC0,lastC1⟩

theorem Word.shallow247 {α : Type} {s : Finset α} (w : Sweep s) (W : Window w.L)
    (n : s.card=29) (high : 75 ≤ w.gates W 15) : 247 ≤ w.shallow 11 :=
  w.shallow247_of_books W n high prices26 ends26

end H30
