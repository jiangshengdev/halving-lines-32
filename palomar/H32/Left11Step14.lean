module

public import H32.Left11Step15
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Left11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x14_0 : Nat := readLE% "Left11/14.0.dat"
theorem e14_0 : Priced 2 2 x14_0 x15_0 := checked (by decide +kernel)
noncomputable def x14_1 : Nat := readLE% "Left11/14.1.dat"
theorem e14_1 : Priced 2 2 x14_1 x15_1 := checked (by decide +kernel)
noncomputable def x14_2 : Nat := readLE% "Left11/14.2.dat"
theorem e14_2 : Priced 2 2 x14_2 x15_2 := checked (by decide +kernel)
noncomputable def x14_3 : Nat := readLE% "Left11/14.3.dat"
theorem e14_3 : Priced 2 2 x14_3 x15_3 := checked (by decide +kernel)
noncomputable def x14_4 : Nat := readLE% "Left11/14.4.dat"
theorem e14_4 : Priced 2 2 x14_4 x15_4 := checked (by decide +kernel)
noncomputable def x14_5 : Nat := readLE% "Left11/14.5.dat"
theorem e14_5 : Priced 2 2 x14_5 x15_5 := checked (by decide +kernel)
noncomputable def x14_6 : Nat := readLE% "Left11/14.6.dat"
theorem e14_6 : Priced 2 2 x14_6 x15_6 := checked (by decide +kernel)
noncomputable def x14_7 : Nat := readLE% "Left11/14.7.dat"
theorem e14_7 : Priced 2 2 x14_7 x15_7 := checked (by decide +kernel)
noncomputable def x14_8 : Nat := readLE% "Left11/14.8.dat"
theorem e14_8 : Priced 2 2 x14_8 x15_8 := checked (by decide +kernel)
noncomputable def x14_9 : Nat := readLE% "Left11/14.9.dat"
theorem e14_9 : Priced 2 2 x14_9 x15_9 := checked (by decide +kernel)
noncomputable def x14_10 : Nat := readLE% "Left11/14.10.dat"
theorem e14_10 : Priced 2 2 x14_10 x15_10 := checked (by decide +kernel)
noncomputable def p14 : Plane := [x14_0, x14_1, x14_2, x14_3, x14_4, x14_5, x14_6, x14_7, x14_8, x14_9, x14_10]
theorem c14 : Book 2 2 p14 p15 := by
  apply combine
  · exact e14_0
  · exact e14_1
  · exact e14_2
  · exact e14_3
  · exact e14_4
  · exact e14_5
  · exact e14_6
  · exact e14_7
  · exact e14_8
  · exact e14_9
  · exact e14_10
  · decide +kernel

end H30.Cert.Left11
