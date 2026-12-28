module

public import Sharp.JoinTests

@[expose] public section

namespace H30.Join

set_option maxHeartbeats 0 in
theorem end_checked : Budget.active.all verifyEnd = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem adjustment_checked : smallTable.all verifyAdjustments = true := by decide +kernel

end H30.Join
