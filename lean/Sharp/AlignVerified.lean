module

public import Sharp.JoinSelect
public import Sharp.AlignG852
public import Sharp.AlignG762
public import Sharp.AlignG861
public import Sharp.AlignG672
public import Sharp.AlignG771
public import Sharp.AlignG582
public import Sharp.AlignG681

@[expose] public section

namespace H30.Align.Check
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def allArcs :=
  G852.pairs.map Prod.fst ++
  G762.pairs.map Prod.fst ++
  G861.pairs.map Prod.fst ++
  G672.pairs.map Prod.fst ++
  G771.pairs.map Prod.fst ++
  G582.pairs.map Prod.fst ++
  G681.pairs.map Prod.fst

theorem complete : Join.selected = allArcs := by decide +kernel

theorem selected_ok : Join.selectedOK := by
  intro r h
  rw [complete] at h
  simp only [allArcs,List.mem_append] at h
  rcases h with h|h
  case inr => exact G681.covered _ h
  rcases h with h|h
  case inr => exact G582.covered _ h
  rcases h with h|h
  case inr => exact G771.covered _ h
  rcases h with h|h
  case inr => exact G672.covered _ h
  rcases h with h|h
  case inr => exact G861.covered _ h
  rcases h with h|h
  case inr => exact G762.covered _ h
  exact G852.covered _ h

end H30.Align.Check
