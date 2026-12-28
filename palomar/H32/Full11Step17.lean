module

public import H32.Full11Step18
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Full11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x17_0 : Nat := readLE% "Full11/17.0.dat"
theorem e17_0 : Priced 1 4 x17_0 x18_0 := checked (by decide +kernel)
noncomputable def x17_1 : Nat := readLE% "Full11/17.1.dat"
theorem e17_1 : Priced 1 4 x17_1 x18_1 := checked (by decide +kernel)
noncomputable def x17_2 : Nat := readLE% "Full11/17.2.dat"
theorem e17_2 : Priced 1 4 x17_2 x18_2 := checked (by decide +kernel)
noncomputable def x17_3 : Nat := readLE% "Full11/17.3.dat"
theorem e17_3 : Priced 1 4 x17_3 x18_3 := checked (by decide +kernel)
noncomputable def x17_4 : Nat := readLE% "Full11/17.4.dat"
theorem e17_4 : Priced 1 4 x17_4 x18_4 := checked (by decide +kernel)
noncomputable def x17_5 : Nat := readLE% "Full11/17.5.dat"
theorem e17_5 : Priced 1 4 x17_5 x18_5 := checked (by decide +kernel)
noncomputable def x17_6 : Nat := readLE% "Full11/17.6.dat"
theorem e17_6 : Priced 1 4 x17_6 x18_6 := checked (by decide +kernel)
noncomputable def x17_7 : Nat := readLE% "Full11/17.7.dat"
theorem e17_7 : Priced 1 4 x17_7 x18_7 := checked (by decide +kernel)
noncomputable def x17_8 : Nat := readLE% "Full11/17.8.dat"
theorem e17_8 : Priced 1 4 x17_8 x18_8 := checked (by decide +kernel)
noncomputable def x17_9 : Nat := readLE% "Full11/17.9.dat"
theorem e17_9 : Priced 1 4 x17_9 x18_9 := checked (by decide +kernel)
noncomputable def x17_10 : Nat := readLE% "Full11/17.10.dat"
theorem e17_10 : Priced 1 4 x17_10 x18_10 := checked (by decide +kernel)
noncomputable def p17 : Plane := [x17_0, x17_1, x17_2, x17_3, x17_4, x17_5, x17_6, x17_7, x17_8, x17_9, x17_10]
theorem c17 : Book 1 4 p17 p18 := by
  apply combine
  · exact e17_0
  · exact e17_1
  · exact e17_2
  · exact e17_3
  · exact e17_4
  · exact e17_5
  · exact e17_6
  · exact e17_7
  · exact e17_8
  · exact e17_9
  · exact e17_10
  · decide +kernel

end H30.Cert.Full11
