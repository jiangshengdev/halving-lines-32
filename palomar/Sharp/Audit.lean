module

public import Sharp.Exact
public import Sharp.Controls

@[expose] public section

/-! Concrete coverage counts for the integrated kernel audit. The extremal
theorem itself imports no negative control. -/
namespace H30
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem counts_verified :
    Budget.boxes.length = 50 ∧ Budget.active.length = 9 ∧
    (Budget.active.map fun q => (Budget.vectors q.c q.m).length).sum = 273 ∧
    Join.smallTable.length = 92 ∧
    (Join.smallTable.map fun r => r.entries.length).sum = 480 ∧
    Join.LocalSmall.plans.length = 203 ∧ Join.selected.length = 304 := by
  decide +kernel

theorem endpoints_verified (q : Budget.Active) (hq : q ∈ Budget.active)
    (x : List Nat) (hx : x ∈ Budget.vectors q.c q.m) :
    Join.endpoint q x = true := by
  have eq := List.all_eq_true.mp Join.end_checked q hq
  unfold Join.verifyEnd at eq
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp eq).2 x hx

end H30
