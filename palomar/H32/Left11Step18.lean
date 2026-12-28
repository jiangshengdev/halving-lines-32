module

public import H32.Left11Step19
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Left11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x18_0 : Nat := readLE% "Left11/18.0.dat"
theorem e18_0 : Priced 2 6 x18_0 x19_0 := checked (by decide +kernel)
noncomputable def x18_1 : Nat := readLE% "Left11/18.1.dat"
theorem e18_1 : Priced 2 6 x18_1 x19_1 := checked (by decide +kernel)
noncomputable def x18_2 : Nat := readLE% "Left11/18.2.dat"
theorem e18_2 : Priced 2 6 x18_2 x19_2 := checked (by decide +kernel)
noncomputable def x18_3 : Nat := readLE% "Left11/18.3.dat"
theorem e18_3 : Priced 2 6 x18_3 x19_3 := checked (by decide +kernel)
noncomputable def x18_4 : Nat := readLE% "Left11/18.4.dat"
theorem e18_4 : Priced 2 6 x18_4 x19_4 := checked (by decide +kernel)
noncomputable def x18_5 : Nat := readLE% "Left11/18.5.dat"
theorem e18_5 : Priced 2 6 x18_5 x19_5 := checked (by decide +kernel)
noncomputable def x18_6 : Nat := readLE% "Left11/18.6.dat"
theorem e18_6 : Priced 2 6 x18_6 x19_6 := checked (by decide +kernel)
noncomputable def x18_7 : Nat := readLE% "Left11/18.7.dat"
theorem e18_7 : Priced 2 6 x18_7 x19_7 := checked (by decide +kernel)
noncomputable def x18_8 : Nat := readLE% "Left11/18.8.dat"
theorem e18_8 : Priced 2 6 x18_8 x19_8 := checked (by decide +kernel)
noncomputable def x18_9 : Nat := readLE% "Left11/18.9.dat"
theorem e18_9 : Priced 2 6 x18_9 x19_9 := checked (by decide +kernel)
noncomputable def x18_10 : Nat := readLE% "Left11/18.10.dat"
theorem e18_10 : Priced 2 6 x18_10 x19_10 := checked (by decide +kernel)
noncomputable def p18 : Plane := [x18_0, x18_1, x18_2, x18_3, x18_4, x18_5, x18_6, x18_7, x18_8, x18_9, x18_10]
theorem c18 : Book 2 6 p18 p19 := by
  apply combine
  · exact e18_0
  · exact e18_1
  · exact e18_2
  · exact e18_3
  · exact e18_4
  · exact e18_5
  · exact e18_6
  · exact e18_7
  · exact e18_8
  · exact e18_9
  · exact e18_10
  · decide +kernel

end H30.Cert.Left11
