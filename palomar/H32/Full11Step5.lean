module

public import H32.Full11Step14
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Full11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x5_0 : Nat := readLE% "Full11/5.0.dat"
theorem e5_0 : Priced 1 1 x5_0 x14_0 := checked (by decide +kernel)
noncomputable def x5_1 : Nat := readLE% "Full11/5.1.dat"
theorem e5_1 : Priced 1 1 x5_1 x14_1 := checked (by decide +kernel)
noncomputable def x5_2 : Nat := readLE% "Full11/5.2.dat"
theorem e5_2 : Priced 1 1 x5_2 x14_2 := checked (by decide +kernel)
noncomputable def x5_3 : Nat := readLE% "Full11/5.3.dat"
theorem e5_3 : Priced 1 1 x5_3 x14_3 := checked (by decide +kernel)
noncomputable def x5_4 : Nat := readLE% "Full11/5.4.dat"
theorem e5_4 : Priced 1 1 x5_4 x14_4 := checked (by decide +kernel)
noncomputable def x5_5 : Nat := readLE% "Full11/5.5.dat"
theorem e5_5 : Priced 1 1 x5_5 x14_5 := checked (by decide +kernel)
noncomputable def x5_6 : Nat := readLE% "Full11/5.6.dat"
theorem e5_6 : Priced 1 1 x5_6 x14_6 := checked (by decide +kernel)
noncomputable def x5_7 : Nat := readLE% "Full11/5.7.dat"
theorem e5_7 : Priced 1 1 x5_7 x14_7 := checked (by decide +kernel)
noncomputable def x5_8 : Nat := readLE% "Full11/5.8.dat"
theorem e5_8 : Priced 1 1 x5_8 x14_8 := checked (by decide +kernel)
noncomputable def x5_9 : Nat := readLE% "Full11/5.9.dat"
theorem e5_9 : Priced 1 1 x5_9 x14_9 := checked (by decide +kernel)
noncomputable def x5_10 : Nat := readLE% "Full11/5.10.dat"
theorem e5_10 : Priced 1 1 x5_10 x14_10 := checked (by decide +kernel)
noncomputable def p5 : Plane := [x5_0, x5_1, x5_2, x5_3, x5_4, x5_5, x5_6, x5_7, x5_8, x5_9, x5_10]
theorem c5 : Book 1 1 p5 p14 := by
  apply combine
  · exact e5_0
  · exact e5_1
  · exact e5_2
  · exact e5_3
  · exact e5_4
  · exact e5_5
  · exact e5_6
  · exact e5_7
  · exact e5_8
  · exact e5_9
  · exact e5_10
  · decide +kernel

end H30.Cert.Full11
