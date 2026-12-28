module
public import H32.Case26
public import H32.G26ABoth
public import H32.G26BLeft1
public import H32.G26CRight1
@[expose] public section

namespace H30.Chip
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem lastA1 : EndCase 1 1 1 0 1 0 :=
  endCase G26ABoth.verified G26BLeft1.verified G26CRight1.verified
    (by decide) (by decide +kernel)

end H30.Chip
