module

public import Sharp.T11a
public import Sharp.T12a
public import Sharp.LocalSmallDone

@[expose] public section

/-! Sanity checks on the detectors. Each one changes a concrete input.
They do not enter the proof of the extremal value. -/
namespace H30.Cert.Controls
open Join Join.LocalSmall

set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- Raise the first price to 127, leaving every other price unchanged. -/
noncomputable def inflated : Plane :=
  (T11a.v0 / 256 * 256 + 127) :: T11a.p0.tail

theorem reject_first_price :
    inspect 11 inflated T11a.p0 ordinary 0 = false := by decide +kernel

theorem reject_digit_link :
    comparePage 10 inflated 0 T11a.p0 0 0 = false := by decide +kernel

theorem reject_smaller_ceiling :
    init true 12 6 36 113 (T12a.R0 6 0) = false := by decide +kernel

theorem reject_missing_ticket :
    batch (plans.drop 1) smallTable tests = false := by decide +kernel

end H30.Cert.Controls
