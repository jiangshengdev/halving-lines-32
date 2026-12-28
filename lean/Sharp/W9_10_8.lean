module

public import Sharp.Dense
public import Sharp.DryData
public import H28.Finite.DataLoader

@[expose] public section

/-! Every proposed price is read as a natural number literal. The guarded
inequalities below are evaluated by the Lean kernel. -/
namespace H30.Cert.W9_10_8
open H30.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def p17 : Price := readLE% "../.lake/price/W9_10_8/17.bin"
noncomputable def p16 : Price := readLE% "../.lake/price/W9_10_8/16.bin"
noncomputable def p15 : Price := readLE% "../.lake/price/W9_10_8/15.bin"
noncomputable def p14 : Price := readLE% "../.lake/price/W9_10_8/14.bin"
noncomputable def p13 : Price := readLE% "../.lake/price/W9_10_8/13.bin"
noncomputable def p12 : Price := readLE% "../.lake/price/W9_10_8/12.bin"
noncomputable def p11 : Price := readLE% "../.lake/price/W9_10_8/11.bin"
noncomputable def p10 : Price := p11
noncomputable def p9 : Price := p11
noncomputable def p8 : Price := p11
noncomputable def p7 : Price := p11
noncomputable def p6 : Price := p11
noncomputable def p5 : Price := p11
noncomputable def p4 : Price := p11
noncomputable def p3 : Price := p12
noncomputable def p2 : Price := readLE% "../.lake/price/W9_10_8/2.bin"
noncomputable def p1 : Price := readLE% "../.lake/price/W9_10_8/1.bin"
noncomputable def p0 : Price := readLE% "../.lake/price/W9_10_8/0.bin"
noncomputable def p18 : Price := 0

def c0 : Col := ⟨false,10,9,0⟩
theorem d0 : dense 9 c0 p0 p1 false = true := by decide +kernel
def c1 : Col := ⟨false,11,9,0⟩
theorem d1 : dense 9 c1 p1 p2 false = true := by decide +kernel
def c2 : Col := ⟨false,12,9,0⟩
theorem d2 : dense 9 c2 p2 p3 false = true := by decide +kernel
def c3 : Col := ⟨false,13,9,0⟩
theorem d3 : dense 9 c3 p3 p4 false = true := by decide +kernel
def c4 : Col := ⟨false,14,9,0⟩
theorem d4 : dense 9 c4 p4 p5 false = true := by decide +kernel
def c5 : Col := ⟨false,15,9,0⟩
theorem d5 : dense 9 c5 p5 p6 false = true := by decide +kernel
def c6 : Col := ⟨false,16,9,0⟩
theorem d6 : dense 9 c6 p6 p7 false = true := by decide +kernel
def c7 : Col := ⟨false,17,9,0⟩
theorem d7 : dense 9 c7 p7 p8 false = true := by decide +kernel
def c8 : Col := ⟨true,17,9,0⟩
theorem d8 : dense 9 c8 p8 p9 false = true := by decide +kernel
def c9 : Col := ⟨true,16,9,0⟩
theorem d9 : dense 9 c9 p9 p10 false = true := by decide +kernel
def c10 : Col := ⟨true,15,9,0⟩
theorem d10 : dense 9 c10 p10 p11 false = true := by decide +kernel
def c11 : Col := ⟨true,14,9,0⟩
theorem d11 : dense 9 c11 p11 p12 false = true := by decide +kernel
def c12 : Col := ⟨true,13,9,0⟩
theorem d12 : dense 9 c12 p12 p13 false = true := by decide +kernel
def c13 : Col := ⟨true,12,9,0⟩
theorem d13 : dense 9 c13 p13 p14 false = true := by decide +kernel
def c14 : Col := ⟨true,11,9,0⟩
theorem d14 : dense 9 c14 p14 p15 false = true := by decide +kernel
def c15 : Col := ⟨true,10,9,0⟩
theorem d15 : dense 9 c15 p15 p16 false = true := by decide +kernel
def c16 : Col := ⟨true,9,9,0⟩
theorem d16 : dense 9 c16 p16 p17 false = true := by decide +kernel
def c17 : Col := ⟨true,8,9,0⟩
theorem d17 : dense 9 c17 p17 p18 false = true := by decide +kernel

theorem tables : Tables 9 false (columns 9 10 8 none 0) p0 :=
  .cons d0 (.cons d1 (.cons d2 (.cons d3 (.cons d4 (.cons d5 (.cons d6 (.cons d7 (.cons d8 (.cons d9 (.cons d10 (.cons d11 (.cons d12 (.cons d13 (.cons d14 (.cons d15 (.cons d16 (.cons d17 (.nil))))))))))))))))))

theorem bound : Dry.WCap 9 10 8 29 := by
  intro hs path
  have h := tables.bound (by decide) path (good_plain hs)
  exact h.trans (by decide +kernel)

end H30.Cert.W9_10_8
