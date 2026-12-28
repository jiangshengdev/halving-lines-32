module
public import H32.Case26
public import H32.G26ABoth
public import H32.G26BLeft0
public import H32.G26CRight0
@[expose] public section

namespace H30.Chip
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem lastA0 : EndCase 0 1 1 0 1 0 :=
  endCase G26ABoth.verified G26BLeft0.verified G26CRight0.verified
    (by decide) (by decide +kernel)

end H30.Chip
