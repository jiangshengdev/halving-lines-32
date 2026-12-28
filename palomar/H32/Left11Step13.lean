module

public import H32.Left11Step14
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Left11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x13_0 : Nat := readLE% "Left11/13.0.dat"
theorem e13_0 : Priced 2 1 x13_0 x14_0 := checked (by decide +kernel)
noncomputable def x13_1 : Nat := readLE% "Left11/13.1.dat"
theorem e13_1 : Priced 2 1 x13_1 x14_1 := checked (by decide +kernel)
noncomputable def x13_2 : Nat := readLE% "Left11/13.2.dat"
theorem e13_2 : Priced 2 1 x13_2 x14_2 := checked (by decide +kernel)
noncomputable def x13_3 : Nat := readLE% "Left11/13.3.dat"
theorem e13_3 : Priced 2 1 x13_3 x14_3 := checked (by decide +kernel)
noncomputable def x13_4 : Nat := readLE% "Left11/13.4.dat"
theorem e13_4 : Priced 2 1 x13_4 x14_4 := checked (by decide +kernel)
noncomputable def x13_5 : Nat := readLE% "Left11/13.5.dat"
theorem e13_5 : Priced 2 1 x13_5 x14_5 := checked (by decide +kernel)
noncomputable def x13_6 : Nat := readLE% "Left11/13.6.dat"
theorem e13_6 : Priced 2 1 x13_6 x14_6 := checked (by decide +kernel)
noncomputable def x13_7 : Nat := readLE% "Left11/13.7.dat"
theorem e13_7 : Priced 2 1 x13_7 x14_7 := checked (by decide +kernel)
noncomputable def x13_8 : Nat := readLE% "Left11/13.8.dat"
theorem e13_8 : Priced 2 1 x13_8 x14_8 := checked (by decide +kernel)
noncomputable def x13_9 : Nat := readLE% "Left11/13.9.dat"
theorem e13_9 : Priced 2 1 x13_9 x14_9 := checked (by decide +kernel)
noncomputable def x13_10 : Nat := readLE% "Left11/13.10.dat"
theorem e13_10 : Priced 2 1 x13_10 x14_10 := checked (by decide +kernel)
noncomputable def p13 : Plane := [x13_0, x13_1, x13_2, x13_3, x13_4, x13_5, x13_6, x13_7, x13_8, x13_9, x13_10]
theorem c13 : Book 2 1 p13 p14 := by
  apply combine
  · exact e13_0
  · exact e13_1
  · exact e13_2
  · exact e13_3
  · exact e13_4
  · exact e13_5
  · exact e13_6
  · exact e13_7
  · exact e13_8
  · exact e13_9
  · exact e13_10
  · decide +kernel

end H30.Cert.Left11
