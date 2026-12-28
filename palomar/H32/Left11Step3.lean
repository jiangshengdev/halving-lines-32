module

public import H32.Left11Step4
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Left11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x3_0 : Nat := readLE% "Left11/3.0.dat"
theorem e3_0 : Priced 2 2 x3_0 x4_0 := checked (by decide +kernel)
noncomputable def x3_1 : Nat := readLE% "Left11/3.1.dat"
theorem e3_1 : Priced 2 2 x3_1 x4_1 := checked (by decide +kernel)
noncomputable def x3_2 : Nat := readLE% "Left11/3.2.dat"
theorem e3_2 : Priced 2 2 x3_2 x4_2 := checked (by decide +kernel)
noncomputable def x3_3 : Nat := readLE% "Left11/3.3.dat"
theorem e3_3 : Priced 2 2 x3_3 x4_3 := checked (by decide +kernel)
noncomputable def x3_4 : Nat := readLE% "Left11/3.4.dat"
theorem e3_4 : Priced 2 2 x3_4 x4_4 := checked (by decide +kernel)
noncomputable def x3_5 : Nat := readLE% "Left11/3.5.dat"
theorem e3_5 : Priced 2 2 x3_5 x4_5 := checked (by decide +kernel)
noncomputable def x3_6 : Nat := readLE% "Left11/3.6.dat"
theorem e3_6 : Priced 2 2 x3_6 x4_6 := checked (by decide +kernel)
noncomputable def x3_7 : Nat := readLE% "Left11/3.7.dat"
theorem e3_7 : Priced 2 2 x3_7 x4_7 := checked (by decide +kernel)
noncomputable def x3_8 : Nat := readLE% "Left11/3.8.dat"
theorem e3_8 : Priced 2 2 x3_8 x4_8 := checked (by decide +kernel)
noncomputable def x3_9 : Nat := readLE% "Left11/3.9.dat"
theorem e3_9 : Priced 2 2 x3_9 x4_9 := checked (by decide +kernel)
noncomputable def x3_10 : Nat := readLE% "Left11/3.10.dat"
theorem e3_10 : Priced 2 2 x3_10 x4_10 := checked (by decide +kernel)
noncomputable def p3 : Plane := [x3_0, x3_1, x3_2, x3_3, x3_4, x3_5, x3_6, x3_7, x3_8, x3_9, x3_10]
theorem c3 : Book 2 2 p3 p4 := by
  apply combine
  · exact e3_0
  · exact e3_1
  · exact e3_2
  · exact e3_3
  · exact e3_4
  · exact e3_5
  · exact e3_6
  · exact e3_7
  · exact e3_8
  · exact e3_9
  · exact e3_10
  · decide +kernel

end H30.Cert.Left11
