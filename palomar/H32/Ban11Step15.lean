module

public import H32.Ban11Step17
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Ban11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x15_0 : Nat := readLE% "Ban11/15.0.dat"
theorem e15_0 : Priced 2 2 x15_0 x17_0 := checked (by decide +kernel)
noncomputable def x15_1 : Nat := readLE% "Ban11/15.1.dat"
theorem e15_1 : Priced 2 2 x15_1 x17_1 := checked (by decide +kernel)
noncomputable def x15_2 : Nat := readLE% "Ban11/15.2.dat"
theorem e15_2 : Priced 2 2 x15_2 x17_2 := checked (by decide +kernel)
noncomputable def x15_3 : Nat := readLE% "Ban11/15.3.dat"
theorem e15_3 : Priced 2 2 x15_3 x17_3 := checked (by decide +kernel)
noncomputable def x15_4 : Nat := readLE% "Ban11/15.4.dat"
theorem e15_4 : Priced 2 2 x15_4 x17_4 := checked (by decide +kernel)
noncomputable def x15_5 : Nat := readLE% "Ban11/15.5.dat"
theorem e15_5 : Priced 2 2 x15_5 x17_5 := checked (by decide +kernel)
noncomputable def x15_6 : Nat := readLE% "Ban11/15.6.dat"
theorem e15_6 : Priced 2 2 x15_6 x17_6 := checked (by decide +kernel)
noncomputable def x15_7 : Nat := readLE% "Ban11/15.7.dat"
theorem e15_7 : Priced 2 2 x15_7 x17_7 := checked (by decide +kernel)
noncomputable def x15_8 : Nat := readLE% "Ban11/15.8.dat"
theorem e15_8 : Priced 2 2 x15_8 x17_8 := checked (by decide +kernel)
noncomputable def x15_9 : Nat := readLE% "Ban11/15.9.dat"
theorem e15_9 : Priced 2 2 x15_9 x17_9 := checked (by decide +kernel)
noncomputable def x15_10 : Nat := readLE% "Ban11/15.10.dat"
theorem e15_10 : Priced 2 2 x15_10 x17_10 := checked (by decide +kernel)
noncomputable def p15 : Plane := [x15_0, x15_1, x15_2, x15_3, x15_4, x15_5, x15_6, x15_7, x15_8, x15_9, x15_10]
theorem c15 : Book 2 2 p15 p17 := by
  apply combine
  · exact e15_0
  · exact e15_1
  · exact e15_2
  · exact e15_3
  · exact e15_4
  · exact e15_5
  · exact e15_6
  · exact e15_7
  · exact e15_8
  · exact e15_9
  · exact e15_10
  · decide +kernel

end H30.Cert.Ban11
