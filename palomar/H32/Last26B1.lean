module
public import H32.Case26
public import H32.G26ARight1
public import H32.G26BBoth
public import H32.G26CLeft1
@[expose] public section

namespace H30.Chip
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem lastB1 : EndCase 1 0 1 1 1 0 :=
  endCase G26ARight1.verified G26BBoth.verified G26CLeft1.verified
    (by decide) (by decide +kernel)

end H30.Chip
