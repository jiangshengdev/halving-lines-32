module

public import Sharp.Ready
public import Sharp.Endpoints
public import Sharp.T12f

@[expose] public section

/-! All remaining parameters are supplied by kernel-checked prices. -/
namespace H30
open Cert

theorem boxes_verified : ∀ w ∈ Budget.boxes, w.Sound :=
  all_boxes T12f.sound

theorem ledger : Ledger := prepared T12f.sound terminal_verified

/-- Bound the middle gate of every reduced reversal word on 30 labels. -/
theorem word_upper70 {α : Type} {s : Finset α} (w : Sweep s) (n : s.card = 30) :
    w.count (fun g => g=15) ≤ 70 :=
  ledger.word w n

end H30
