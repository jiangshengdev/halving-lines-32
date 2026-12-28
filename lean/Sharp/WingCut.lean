module

public import Sharp.WingSupport

@[expose] public section

/-!
A cut is never crossed on the low-free side. If the first two caps
also protect the cut two places earlier, those two releases have digit
zero. The remaining prefix then contains only smaller labels.
-/
namespace H30.Wing
open H30.Finite H28.Finite.Rank
variable {k a b c d i j q t p x y : Nat} {v w l r X Y : List Nat} {strict : Bool}


theorem take_swap (h : Asc v i w) (off : i ≠ c) : (v.take c).Perm (w.take c) := by
  cases h with
  | @mk l r x y xy =>
    by_cases lt : c ≤ l.length
    · rw [List.take_append_of_le_length lt,List.take_append_of_le_length lt]
    · rw [show c=l.length+(c-(l.length+2)+2) by omega,List.take_append,List.take_append]
      simp only [Nat.add_sub_cancel_left,List.take_succ_cons]
      exact List.Perm.append_left _ (.swap ..)

theorem behind_swap (h : Asc v i w) (lo : i < c) : v.drop c = w.drop c := by
  cases h with
  | @mk l r x y xy =>
    rw [show c=l.length+(c-(l.length+2)+2) by omega,List.drop_append,List.drop_append]
    simp only [Nat.add_sub_cancel_left]
    rfl

theorem active_swap (h : Asc v i w) (hi : c < i) : Asc (v.drop c) (i-c) (w.drop c) := by
  cases h with
  | @mk l r x y xy =>
    have p : c ≤ l.length := by omega
    rw [List.drop_append_of_le_length p,List.drop_append_of_le_length p]
    have u := Asc.mk (l.drop c) r xy
    rw [List.length_drop,show l.length-c+1 = l.length+1-c by omega] at u
    exact u

private theorem less_range (d k : Nat) : less d (List.range k) ≤ d := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    by_cases h : k < d
    · exact le_trans (show less d _ ≤ (List.range (k+1)).length from List.countP_le_length)
        (by rw [List.length_range]; omega)
    · simp only [less,List.range_succ,List.countP_append,List.countP_cons,List.countP_nil,
        decide_eq_true_eq,ite_eq_right h,Nat.add_zero]
      exact ih

/-- For each protected subcut the prefix contains only small labels.
When no shorter subcut is protected, this concerns just the current cut. -/
def Safe (d c : Nat) (v : List Nat) : Prop :=
  ∀ j, min c d ≤ j → j ≤ c → ∀ z ∈ v.take j, z < max j d

theorem Safe.start (d c k : Nat) : Safe d c (List.range k) := by
  intro j _ _ z hz
  rw [List.take_range,List.mem_range] at hz
  omega

theorem Safe.shrink (h : Safe d (c+1) v) : Safe d c v := by
  intro j lo hi z hz
  by_cases m : min (c+1) d ≤ j
  · exact h j m (by omega) z hz
  · have incl : v.take j ⊆ v.take (c+1) := by
      have e : (v.take (c+1)).take j = v.take j := by
        rw [List.take_take,min_eq_left (by omega)]
      exact e ▸ List.take_subset j (v.take (c+1))
    have := h (c+1) (by omega) le_rfl z (incl hz)
    omega

theorem Safe.advance (safe : Safe (reserve k a X) c v) (lc : c ≤ 12-a)
    (step : Asc v i w) (off : i ≠ c) (cap : c = 0 ∨ i < (X[12-a-c]?).getD k) :
    Safe (reserve k a X) c w := by
  intro j lo hi z hz
  have neq : i ≠ j := by
    intro eq
    subst j
    unfold reserve at lo
    split at lo
    · rename_i bound
      rcases cap with no|bound'
      · omega
      rcases (show 12-a-c = 0 ∨ 12-a-c = 1 by omega) with e|e <;> rw [e] at bound' <;> omega
    · omega
  exact safe j lo hi z ((take_swap step neq).mem_iff.mpr hz)

theorem Safe.release (safe : Safe d (c+1) v) (perm : v.Perm (List.range k))
    (lt : c < v.length) : less v[c] (v.drop (c+1)) ≤ d-(c+1) := by
  have hv := safe (c+1) (by omega) le_rfl
  have x : v[c] < max (c+1) d := by
    apply hv
    rw [List.take_succ_eq_append_getElem lt]
    exact List.mem_append.mpr (.inr List.mem_cons_self)
  have high := less_mono x.le (v.drop (c+1))
  have low : less (max (c+1) d) (v.take (c+1)) = c+1 := by
    unfold less
    rw [List.countP_eq_length.mpr (fun z hz => decide_eq_true (hv z hz)),
      List.length_take,min_eq_left lt]
  have bound : less (max (c+1) d) v ≤ max (c+1) d := by
    exact le_trans (List.Perm.countP_eq _ perm).le (less_range _ _)
  have sum : less (max (c+1) d) (v.take (c+1)) + less (max (c+1) d) (v.drop (c+1)) =
      less (max (c+1) d) v := by
    rw [less,less,less,← List.countP_append,List.take_append_drop]
  omega

end H30.Wing
