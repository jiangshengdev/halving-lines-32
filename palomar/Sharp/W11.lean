module

public import Sharp.W11Left
public import Sharp.W11Mid

@[expose] public section

/-!
No free labels. Universal upper bounds on twice the center count
minus the number of occupied center cells. The second certificate is
one unit stronger than the bound required by Scene.no_free_small.
-/
namespace H30.Cert

theorem w11left : Dry.WCap 11 9 7 43 := W11Left.bound

theorem w11mid : Dry.WCap 11 8 8 43 := by
  intro hs path
  exact (W11Mid.bound path).trans (by decide)

end H30.Cert
