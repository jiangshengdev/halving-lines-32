module

public import H32.Full11Step5
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Full11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x4_0 : Nat := readLE% "Full11/4.0.dat"
theorem e4_0 : Priced 1 2 x4_0 x5_0 := checked (by decide +kernel)
noncomputable def x4_1 : Nat := readLE% "Full11/4.1.dat"
theorem e4_1 : Priced 1 2 x4_1 x5_1 := checked (by decide +kernel)
noncomputable def x4_2 : Nat := readLE% "Full11/4.2.dat"
theorem e4_2 : Priced 1 2 x4_2 x5_2 := checked (by decide +kernel)
noncomputable def x4_3 : Nat := readLE% "Full11/4.3.dat"
theorem e4_3 : Priced 1 2 x4_3 x5_3 := checked (by decide +kernel)
noncomputable def x4_4 : Nat := readLE% "Full11/4.4.dat"
theorem e4_4 : Priced 1 2 x4_4 x5_4 := checked (by decide +kernel)
noncomputable def x4_5 : Nat := readLE% "Full11/4.5.dat"
theorem e4_5 : Priced 1 2 x4_5 x5_5 := checked (by decide +kernel)
noncomputable def x4_6 : Nat := readLE% "Full11/4.6.dat"
theorem e4_6 : Priced 1 2 x4_6 x5_6 := checked (by decide +kernel)
noncomputable def x4_7 : Nat := readLE% "Full11/4.7.dat"
theorem e4_7 : Priced 1 2 x4_7 x5_7 := checked (by decide +kernel)
noncomputable def x4_8 : Nat := readLE% "Full11/4.8.dat"
theorem e4_8 : Priced 1 2 x4_8 x5_8 := checked (by decide +kernel)
noncomputable def x4_9 : Nat := readLE% "Full11/4.9.dat"
theorem e4_9 : Priced 1 2 x4_9 x5_9 := checked (by decide +kernel)
noncomputable def x4_10 : Nat := readLE% "Full11/4.10.dat"
theorem e4_10 : Priced 1 2 x4_10 x5_10 := checked (by decide +kernel)
noncomputable def p4 : Plane := [x4_0, x4_1, x4_2, x4_3, x4_4, x4_5, x4_6, x4_7, x4_8, x4_9, x4_10]
theorem c4 : Book 1 2 p4 p5 := by
  apply combine
  · exact e4_0
  · exact e4_1
  · exact e4_2
  · exact e4_3
  · exact e4_4
  · exact e4_5
  · exact e4_6
  · exact e4_7
  · exact e4_8
  · exact e4_9
  · exact e4_10
  · decide +kernel

end H30.Cert.Full11
