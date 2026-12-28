module

public import Sharp.Residual
public import Sharp.T12a
public import Sharp.T12b
public import Sharp.T12c
public import Sharp.T12d
public import Sharp.T12e

@[expose] public section

/-! Direct and weighted terminal bounds apply to each exact residual key. -/
namespace H30
open Cert

theorem terminal_verified : Join.terminalOK := by
  constructor
  · intro w hw
    simp only [Join.extras,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact T12c.sound
    · exact T12d.sound
    · exact T12e.sound
  · intro w hw
    simp only [Join.weights,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact T12a.sound
    · exact T12b.sound

theorem residual_verified : ∀ r ∈ Join.rows, r.closed :=
  Join.rows_of_terminal terminal_verified

end H30
