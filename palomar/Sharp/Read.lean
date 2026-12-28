module

public meta import PageReader

public section

/-! A price path is the original key in the module's committed dictionary. -/
namespace H30.Input
open Lean Elab Term

elab "priceLE% " path:str : term => do
  return ← PageReader.read (← getFileName) path.getString

end H30.Input
