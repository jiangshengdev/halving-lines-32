module
public import H32.Case26
public import H32.G26ALeft1
public import H32.G26BRight1
public import H32.G26CBoth
@[expose] public section

namespace H30.Chip
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem lastC1 : EndCase 1 0 1 0 1 1 :=
  endCase G26ALeft1.verified G26BRight1.verified G26CBoth.verified
    (by decide) (by decide +kernel)

end H30.Chip
