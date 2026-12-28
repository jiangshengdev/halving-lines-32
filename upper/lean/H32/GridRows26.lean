module
public import H32.Chip26
@[expose] public section

/-! Check the larger grids page by page. The logical predicate is
exactly the one used by the smaller grids. -/
namespace H30.Chip
variable {B : Board} {G : Grid} {T c n : Nat}

def Columns (B : Board) (T : Nat) (G : Grid) (n : Nat) : Prop :=
  ∀ d < n, ∀ j ≤ B.last (B.a+d), check B T G (B.a+d) j = true

def Runs (B : Board) (T : Nat) (G : Grid) (c n : Nat) : Prop :=
  ∀ j < n, check B T G c j = true

theorem empty_runs : Runs B T G c 0 := by intro j h; omega

theorem add_run (prev : Runs B T G c n) (ok : check B T G c n=true) :
    Runs B T G c (n+1) := by
  intro j h
  rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|lt
  · exact ok
  · exact prev j lt

theorem empty_cols : Columns B T G 0 := by intro d h; omega

theorem add_col (prev : Columns B T G n)
    (row : Runs B T G (B.a+n) (B.last (B.a+n)+1)) :
    Columns B T G (n+1) := by
  intro d h j hj
  rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|lt
  · exact row j (Nat.lt_succ_of_le hj)
  · exact prev d lt j hj

theorem to_complete (ok : Columns B T G (B.stop-B.a)) : complete B T G=true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply List.all_eq_true.mpr
  intro j hj
  exact ok d (List.mem_range.mp hd) j (Nat.le_of_lt_succ (List.mem_range.mp hj))

end H30.Chip
