module
public import H32.Joint248
public import H32.Task248
@[expose] public section

/-! Interface for the two trims. The four finite-grid results are
the only remaining inputs on 26 labels. All use of the 29-label
shallow bound is on the window of an actual first trim. -/
namespace H30
open Chip

theorem Word.upper77_of_tables {α : Type} {s : Finset α}
    (ub : H32.Retain.Thirty α) (dry : DryClosed78)
    (ten : Dry.WCap 10 10 7 33) (eleven : Dry.WCap 11 9 7 41)
    (prices : Prices) (ends : Ends) (more : PricesMore) (last : LastMore)
    (w : Sweep s) (n : s.card = 32) : w.count (fun g => g=16) ≤ 77 :=
  upper77_of_248 ub (fun v V k h => v.shallow248_of_checks V k h prices ends more last)
    dry ten eleven w n

end H30
