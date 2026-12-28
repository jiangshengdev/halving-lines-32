module

public import Sharp.BudgetEnum

@[expose] public section

namespace H30.Budget

set_option maxHeartbeats 0 in
theorem test0 : exam 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem test1 : exam 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem test2 : exam 2 = true := by decide +kernel

theorem verified {m : Nat} (h : m ≤ 2) : exam m = true := by
  rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with rfl|rfl|rfl
  · exact test0
  · exact test1
  · exact test2

end H30.Budget
