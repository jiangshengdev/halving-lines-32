module

public import H32.Ban11Step19
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Ban11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def x17_0 : Nat := readLE% "Ban11/17.0.dat"
theorem e17_0 : Priced 2 4 x17_0 x19_0 := checked (by decide +kernel)
noncomputable def x17_1 : Nat := readLE% "Ban11/17.1.dat"
theorem e17_1 : Priced 2 4 x17_1 x19_1 := checked (by decide +kernel)
noncomputable def x17_2 : Nat := readLE% "Ban11/17.2.dat"
theorem e17_2 : Priced 2 4 x17_2 x19_2 := checked (by decide +kernel)
noncomputable def x17_3 : Nat := readLE% "Ban11/17.3.dat"
theorem e17_3 : Priced 2 4 x17_3 x19_3 := checked (by decide +kernel)
noncomputable def x17_4 : Nat := readLE% "Ban11/17.4.dat"
theorem e17_4 : Priced 2 4 x17_4 x19_4 := checked (by decide +kernel)
noncomputable def x17_5 : Nat := readLE% "Ban11/17.5.dat"
theorem e17_5 : Priced 2 4 x17_5 x19_5 := checked (by decide +kernel)
noncomputable def x17_6 : Nat := readLE% "Ban11/17.6.dat"
theorem e17_6 : Priced 2 4 x17_6 x19_6 := checked (by decide +kernel)
noncomputable def x17_7 : Nat := readLE% "Ban11/17.7.dat"
theorem e17_7 : Priced 2 4 x17_7 x19_7 := checked (by decide +kernel)
noncomputable def x17_8 : Nat := readLE% "Ban11/17.8.dat"
theorem e17_8 : Priced 2 4 x17_8 x19_8 := checked (by decide +kernel)
noncomputable def x17_9 : Nat := readLE% "Ban11/17.9.dat"
theorem e17_9 : Priced 2 4 x17_9 x19_9 := checked (by decide +kernel)
noncomputable def x17_10 : Nat := readLE% "Ban11/17.10.dat"
theorem e17_10 : Priced 2 4 x17_10 x19_10 := checked (by decide +kernel)
noncomputable def p17 : Plane := [x17_0, x17_1, x17_2, x17_3, x17_4, x17_5, x17_6, x17_7, x17_8, x17_9, x17_10]
theorem c17 : Book 2 4 p17 p19 := by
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

end H30.Cert.Ban11
