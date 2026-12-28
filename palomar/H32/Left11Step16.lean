module

public import H32.Left11Step17
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Left11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x16_0 : Nat := readLE% "Left11/16.0.dat"
theorem e16_0 : Priced 2 4 x16_0 x17_0 := checked (by decide +kernel)
noncomputable def x16_1 : Nat := readLE% "Left11/16.1.dat"
theorem e16_1 : Priced 2 4 x16_1 x17_1 := checked (by decide +kernel)
noncomputable def x16_2 : Nat := readLE% "Left11/16.2.dat"
theorem e16_2 : Priced 2 4 x16_2 x17_2 := checked (by decide +kernel)
noncomputable def x16_3 : Nat := readLE% "Left11/16.3.dat"
theorem e16_3 : Priced 2 4 x16_3 x17_3 := checked (by decide +kernel)
noncomputable def x16_4 : Nat := readLE% "Left11/16.4.dat"
theorem e16_4 : Priced 2 4 x16_4 x17_4 := checked (by decide +kernel)
noncomputable def x16_5 : Nat := readLE% "Left11/16.5.dat"
theorem e16_5 : Priced 2 4 x16_5 x17_5 := checked (by decide +kernel)
noncomputable def x16_6 : Nat := readLE% "Left11/16.6.dat"
theorem e16_6 : Priced 2 4 x16_6 x17_6 := checked (by decide +kernel)
noncomputable def x16_7 : Nat := readLE% "Left11/16.7.dat"
theorem e16_7 : Priced 2 4 x16_7 x17_7 := checked (by decide +kernel)
noncomputable def x16_8 : Nat := readLE% "Left11/16.8.dat"
theorem e16_8 : Priced 2 4 x16_8 x17_8 := checked (by decide +kernel)
noncomputable def x16_9 : Nat := readLE% "Left11/16.9.dat"
theorem e16_9 : Priced 2 4 x16_9 x17_9 := checked (by decide +kernel)
noncomputable def x16_10 : Nat := readLE% "Left11/16.10.dat"
theorem e16_10 : Priced 2 4 x16_10 x17_10 := checked (by decide +kernel)
noncomputable def p16 : Plane := [x16_0, x16_1, x16_2, x16_3, x16_4, x16_5, x16_6, x16_7, x16_8, x16_9, x16_10]
theorem c16 : Book 2 4 p16 p17 := by
  apply combine
  · exact e16_0
  · exact e16_1
  · exact e16_2
  · exact e16_3
  · exact e16_4
  · exact e16_5
  · exact e16_6
  · exact e16_7
  · exact e16_8
  · exact e16_9
  · exact e16_10
  · decide +kernel

end H30.Cert.Left11
