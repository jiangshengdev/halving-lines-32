module
public import H32.CaseMore26
public import H32.G26XWide
public import H32.G26XNoLeft
public import H32.G26XNoRight
public import H32.G26YWide
public import H32.G26YNoLeft
public import H32.G26YNoRight
public import H32.G26ZWide
public import H32.G26ZOnce
@[expose] public section

namespace H30.Chip

theorem more26 : PricesMore :=
  ⟨⟨G26XWide.verified,G26XNoLeft.verified,G26XNoRight.verified⟩,
   ⟨G26YWide.verified,G26YNoLeft.verified,G26YNoRight.verified⟩,
   G26ZWide.verified,G26ZOnce.verified⟩

end H30.Chip
