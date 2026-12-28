module

public import Sharp.WingSupport
public import Sharp.WingLowModel

@[expose] public section

/-! Rank, size and state bounds used to justify the finite wing tables. -/
namespace H30.Wing
open H30.Finite H28.Finite.Rank
variable {k a b c d i j q t p x y : Nat} {v w l r X Y : List Nat} {strict : Bool}


theorem Reach.size (h : Reach k a X strict c v p q) (fit : 12-a ≤ k) :
    v.length+c = k := by
  induction h with
  | start => rw [List.length_drop,List.length_range]; omega
  | asc _ sw _ _ ih => rw [← sw.perm.length_eq]; exact ih
  | release _ _ _ ih => rw [List.length_cons]; omega

theorem Reach.phase (h : Reach k a X strict c v p q) :
    q ≤ 2 ∧ (q ≠ 0 → strict = true ∧ 0 < c) := by
  induction h with
  | start => simp
  | release => simp
  | asc _ _ _ beat ih =>
    unfold stepOK at beat
    split at beat
    · rename_i test
      exact ⟨by split at beat <;> omega,fun _ => ⟨test.1,test.2.1⟩⟩
    · rwa [beat]

theorem LowReach.size (h : LowReach c v p q) : v.length+c = 12 := by
  induction h with
  | start => rfl
  | asc _ sw _ ih => rw [← sw.perm.length_eq]; exact ih
  | low _ _ _ _ _ ih => exact ih
  | normal | keep | pay => rw [List.length_cons]; omega

theorem LowReach.cut_le (h : LowReach c v p q) : c ≤ 5 := by
  induction h <;> omega

theorem LowReach.mode_valid (h : LowReach c v p q) :
    q ≤ 12 ∧ (q > 1 → c ≤ q ∧ 0 < c ∧ (6 ≤ q ∨ c = 1)) := by
  induction h with
  | start => simp
  | asc _ _ _ ih => exact ih
  | @low c y t p x before pos lt ord small ih =>
    have size := before.size
    rw [List.length_cons] at size
    have bound : less y t ≤ t.length := List.countP_le_length
    split <;> omega
  | normal | keep | pay => omega

theorem rank_ordered (ordered : v.Pairwise (· < ·)) : rank v = 0 := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    have d : less x v = 0 :=
      List.countP_eq_zero.mpr (fun z m e => Nat.lt_asymm (first z m) (of_decide_eq_true e))
    rw [rank,d,ih rest,Nat.mul_zero]

theorem rank_start (k c : Nat) : rank ((List.range k).drop c) = 0 :=
  rank_ordered List.pairwise_lt_range.drop

theorem rank_seam (perm : v.Perm (List.range k)) :
    rank (complement k v) + rank v = fact k - 1 := by
  have h := rank_complement (perm.nodup_iff.mpr List.nodup_range)
    (fun z hz => List.mem_range.mp (perm.mem_iff.mp hz))
  rwa [perm.length_eq,List.length_range] at h

end H30.Wing
