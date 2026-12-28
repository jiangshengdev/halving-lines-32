module

public import Sharp.W11Combine
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Left11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x19_0 : Nat := readLE% "Left11/19.0.dat"
theorem e19_0 : Priced 2 7 x19_0 0 := checked (by decide +kernel)
noncomputable def x19_1 : Nat := readLE% "Left11/19.1.dat"
theorem e19_1 : Priced 2 7 x19_1 0 := checked (by decide +kernel)
noncomputable def x19_2 : Nat := readLE% "Left11/19.2.dat"
theorem e19_2 : Priced 2 7 x19_2 0 := checked (by decide +kernel)
noncomputable def x19_3 : Nat := readLE% "Left11/19.3.dat"
theorem e19_3 : Priced 2 7 x19_3 0 := checked (by decide +kernel)
noncomputable def x19_4 : Nat := readLE% "Left11/19.4.dat"
theorem e19_4 : Priced 2 7 x19_4 0 := checked (by decide +kernel)
noncomputable def x19_5 : Nat := readLE% "Left11/19.5.dat"
theorem e19_5 : Priced 2 7 x19_5 0 := checked (by decide +kernel)
noncomputable def x19_6 : Nat := readLE% "Left11/19.6.dat"
theorem e19_6 : Priced 2 7 x19_6 0 := checked (by decide +kernel)
noncomputable def x19_7 : Nat := readLE% "Left11/19.7.dat"
theorem e19_7 : Priced 2 7 x19_7 0 := checked (by decide +kernel)
noncomputable def x19_8 : Nat := readLE% "Left11/19.8.dat"
theorem e19_8 : Priced 2 7 x19_8 0 := checked (by decide +kernel)
noncomputable def x19_9 : Nat := readLE% "Left11/19.9.dat"
theorem e19_9 : Priced 2 7 x19_9 0 := checked (by decide +kernel)
noncomputable def x19_10 : Nat := readLE% "Left11/19.10.dat"
theorem e19_10 : Priced 2 7 x19_10 0 := checked (by decide +kernel)
noncomputable def p19 : Plane := [x19_0, x19_1, x19_2, x19_3, x19_4, x19_5, x19_6, x19_7, x19_8, x19_9, x19_10]
theorem c19 : Book 2 7 p19 [] := by
  apply combine
  · exact e19_0
  · exact e19_1
  · exact e19_2
  · exact e19_3
  · exact e19_4
  · exact e19_5
  · exact e19_6
  · exact e19_7
  · exact e19_8
  · exact e19_9
  · exact e19_10
  · decide +kernel

end H30.Cert.Left11
