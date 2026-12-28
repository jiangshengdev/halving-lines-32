module
public import H32.Case26
public import H32.G26AWide
public import H32.G26BWide
public import H32.G26BOnce
public import H32.G26BNoLeft
public import H32.G26BNoRight
public import H32.G26CWide
public import H32.G26COnce
public import H32.G26CNoLeft
public import H32.G26CNoRight
@[expose] public section

namespace H30.Chip

theorem prices26 : Prices :=
  ⟨G26AWide.verified,
   ⟨G26BWide.verified,G26BOnce.verified,G26BNoLeft.verified,G26BNoRight.verified⟩,
   ⟨G26CWide.verified,G26COnce.verified,G26CNoLeft.verified,G26CNoRight.verified⟩⟩

end H30.Chip
