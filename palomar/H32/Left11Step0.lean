module

public import H32.Left11Step1
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Left11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x0_0 : Nat := readLE% "Left11/0.0.dat"
theorem e0_0 : Priced 2 5 x0_0 x1_0 := checked (by decide +kernel)
noncomputable def x0_1 : Nat := readLE% "Left11/0.1.dat"
theorem e0_1 : Priced 2 5 x0_1 x1_1 := checked (by decide +kernel)
noncomputable def x0_2 : Nat := readLE% "Left11/0.2.dat"
theorem e0_2 : Priced 2 5 x0_2 x1_2 := checked (by decide +kernel)
noncomputable def x0_3 : Nat := readLE% "Left11/0.3.dat"
theorem e0_3 : Priced 2 5 x0_3 x1_3 := checked (by decide +kernel)
noncomputable def x0_4 : Nat := readLE% "Left11/0.4.dat"
theorem e0_4 : Priced 2 5 x0_4 x1_4 := checked (by decide +kernel)
noncomputable def x0_5 : Nat := readLE% "Left11/0.5.dat"
theorem e0_5 : Priced 2 5 x0_5 x1_5 := checked (by decide +kernel)
noncomputable def x0_6 : Nat := readLE% "Left11/0.6.dat"
theorem e0_6 : Priced 2 5 x0_6 x1_6 := checked (by decide +kernel)
noncomputable def x0_7 : Nat := readLE% "Left11/0.7.dat"
theorem e0_7 : Priced 2 5 x0_7 x1_7 := checked (by decide +kernel)
noncomputable def x0_8 : Nat := readLE% "Left11/0.8.dat"
theorem e0_8 : Priced 2 5 x0_8 x1_8 := checked (by decide +kernel)
noncomputable def x0_9 : Nat := readLE% "Left11/0.9.dat"
theorem e0_9 : Priced 2 5 x0_9 x1_9 := checked (by decide +kernel)
noncomputable def x0_10 : Nat := readLE% "Left11/0.10.dat"
theorem e0_10 : Priced 2 5 x0_10 x1_10 := checked (by decide +kernel)
noncomputable def p0 : Plane := [x0_0, x0_1, x0_2, x0_3, x0_4, x0_5, x0_6, x0_7, x0_8, x0_9, x0_10]
theorem c0 : Book 2 5 p0 p1 := by
  apply combine
  · exact e0_0
  · exact e0_1
  · exact e0_2
  · exact e0_3
  · exact e0_4
  · exact e0_5
  · exact e0_6
  · exact e0_7
  · exact e0_8
  · exact e0_9
  · exact e0_10
  · decide +kernel

end H30.Cert.Left11
