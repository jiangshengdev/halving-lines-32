module
public import H32.CaseMore26
public import H32.G26XBoth
public import H32.G26YBoth
public import H32.G26ZBoth
@[expose] public section

namespace H30.Chip
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem allMore26 : LastMore :=
  last_more G26XBoth.verified G26YBoth.verified G26ZBoth.verified (by decide +kernel)

end H30.Chip
