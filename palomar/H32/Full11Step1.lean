module

public import H32.Full11Step2
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Full11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x1_0 : Nat := readLE% "Full11/1.0.dat"
theorem e1_0 : Priced 1 5 x1_0 x2_0 := checked (by decide +kernel)
noncomputable def x1_1 : Nat := readLE% "Full11/1.1.dat"
theorem e1_1 : Priced 1 5 x1_1 x2_1 := checked (by decide +kernel)
noncomputable def x1_2 : Nat := readLE% "Full11/1.2.dat"
theorem e1_2 : Priced 1 5 x1_2 x2_2 := checked (by decide +kernel)
noncomputable def x1_3 : Nat := readLE% "Full11/1.3.dat"
theorem e1_3 : Priced 1 5 x1_3 x2_3 := checked (by decide +kernel)
noncomputable def x1_4 : Nat := readLE% "Full11/1.4.dat"
theorem e1_4 : Priced 1 5 x1_4 x2_4 := checked (by decide +kernel)
noncomputable def x1_5 : Nat := readLE% "Full11/1.5.dat"
theorem e1_5 : Priced 1 5 x1_5 x2_5 := checked (by decide +kernel)
noncomputable def x1_6 : Nat := readLE% "Full11/1.6.dat"
theorem e1_6 : Priced 1 5 x1_6 x2_6 := checked (by decide +kernel)
noncomputable def x1_7 : Nat := readLE% "Full11/1.7.dat"
theorem e1_7 : Priced 1 5 x1_7 x2_7 := checked (by decide +kernel)
noncomputable def x1_8 : Nat := readLE% "Full11/1.8.dat"
theorem e1_8 : Priced 1 5 x1_8 x2_8 := checked (by decide +kernel)
noncomputable def x1_9 : Nat := readLE% "Full11/1.9.dat"
theorem e1_9 : Priced 1 5 x1_9 x2_9 := checked (by decide +kernel)
noncomputable def x1_10 : Nat := readLE% "Full11/1.10.dat"
theorem e1_10 : Priced 1 5 x1_10 x2_10 := checked (by decide +kernel)
noncomputable def p1 : Plane := [x1_0, x1_1, x1_2, x1_3, x1_4, x1_5, x1_6, x1_7, x1_8, x1_9, x1_10]
theorem c1 : Book 1 5 p1 p2 := by
  apply combine
  · exact e1_0
  · exact e1_1
  · exact e1_2
  · exact e1_3
  · exact e1_4
  · exact e1_5
  · exact e1_6
  · exact e1_7
  · exact e1_8
  · exact e1_9
  · exact e1_10
  · decide +kernel

end H30.Cert.Full11
