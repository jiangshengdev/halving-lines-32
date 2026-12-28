module

public import H32.Left11Step3
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Left11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x2_0 : Nat := readLE% "Left11/2.0.dat"
theorem e2_0 : Priced 2 3 x2_0 x3_0 := checked (by decide +kernel)
noncomputable def x2_1 : Nat := readLE% "Left11/2.1.dat"
theorem e2_1 : Priced 2 3 x2_1 x3_1 := checked (by decide +kernel)
noncomputable def x2_2 : Nat := readLE% "Left11/2.2.dat"
theorem e2_2 : Priced 2 3 x2_2 x3_2 := checked (by decide +kernel)
noncomputable def x2_3 : Nat := readLE% "Left11/2.3.dat"
theorem e2_3 : Priced 2 3 x2_3 x3_3 := checked (by decide +kernel)
noncomputable def x2_4 : Nat := readLE% "Left11/2.4.dat"
theorem e2_4 : Priced 2 3 x2_4 x3_4 := checked (by decide +kernel)
noncomputable def x2_5 : Nat := readLE% "Left11/2.5.dat"
theorem e2_5 : Priced 2 3 x2_5 x3_5 := checked (by decide +kernel)
noncomputable def x2_6 : Nat := readLE% "Left11/2.6.dat"
theorem e2_6 : Priced 2 3 x2_6 x3_6 := checked (by decide +kernel)
noncomputable def x2_7 : Nat := readLE% "Left11/2.7.dat"
theorem e2_7 : Priced 2 3 x2_7 x3_7 := checked (by decide +kernel)
noncomputable def x2_8 : Nat := readLE% "Left11/2.8.dat"
theorem e2_8 : Priced 2 3 x2_8 x3_8 := checked (by decide +kernel)
noncomputable def x2_9 : Nat := readLE% "Left11/2.9.dat"
theorem e2_9 : Priced 2 3 x2_9 x3_9 := checked (by decide +kernel)
noncomputable def x2_10 : Nat := readLE% "Left11/2.10.dat"
theorem e2_10 : Priced 2 3 x2_10 x3_10 := checked (by decide +kernel)
noncomputable def p2 : Plane := [x2_0, x2_1, x2_2, x2_3, x2_4, x2_5, x2_6, x2_7, x2_8, x2_9, x2_10]
theorem c2 : Book 2 3 p2 p3 := by
  apply combine
  · exact e2_0
  · exact e2_1
  · exact e2_2
  · exact e2_3
  · exact e2_4
  · exact e2_5
  · exact e2_6
  · exact e2_7
  · exact e2_8
  · exact e2_9
  · exact e2_10
  · decide +kernel

end H30.Cert.Left11
