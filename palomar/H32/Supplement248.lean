module
public import H32.PricesMore26
public import H32.FinishMore26
public import H32.Left11
@[expose] public section

/-! The additional grid and weight certificates after the 247 bound. -/
namespace H30

theorem supplement248 : Chip.PricesMore ∧ Chip.LastMore ∧ Dry.WCap 11 9 7 41 :=
  ⟨Chip.more26,Chip.allMore26,Cert.Left11.bound⟩

end H30
