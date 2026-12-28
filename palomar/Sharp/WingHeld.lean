module

public import Sharp.WingCut
public import Sharp.WingLowModel

@[expose] public section

/-!
The pending mode can be tracked by an actual label. For an exceptional
label y among the first c positions the mode is y+1. Every other label in
the prefix is < 5. Thus ordinary releases retain the token, and releasing
the exceptional label gives exactly its required digit. If the low crossing
took place with c = 1, even a small new label is retained until release.
-/
namespace H30.Wing
open H30.Finite H28.Finite.Rank
variable {k a b c d i j q t p x y : Nat} {v w l r X Y : List Nat} {strict : Bool}


inductive Held (q : Nat) (l : List Nat) : Prop where
  | plain (mode : q ≤ 1) (small : ∀ u ∈ l, u < 5)
  | extra (pend : 2 ≤ q) (upper : q ≤ 12) (big : 6 ≤ q ∨ l.length = 1)
      (inside : q-1 ∈ l) (small : ∀ u ∈ l, u+1 ≠ q → u < 5)

theorem Held.start : Held 0 ((List.range 12).take 5) := by
  apply plain (by decide)
  intro u hu
  rw [List.take_range,List.mem_range] at hu
  exact hu

theorem Held.move (h : Held q l) (e : l.Perm r) : Held q r := by
  cases h with
  | plain m s => exact .plain m (fun z hz => s z (e.mem_iff.mpr hz))
  | extra a b c d s =>
    rw [e.length_eq] at c
    exact .extra a b c (e.mem_iff.mp d) (fun z hz => s z (e.mem_iff.mpr hz))

theorem less_full (perm : v.Perm (List.range k)) (le : x ≤ k) : less x v = x := by
  have key : less x (List.range k) = x := by
    clear perm
    induction k with
    | zero =>
      have h : x = 0 := by omega
      rw [h]
      rfl
    | succ k ih =>
      by_cases n : x ≤ k
      · simp only [less,List.range_succ,List.countP_append,List.countP_cons,List.countP_nil,
          decide_eq_true_eq,ite_eq_right (Nat.not_lt.mpr n),Nat.add_zero]
        exact ih n
      · have h : x = k+1 := by omega
        unfold less
        rw [List.countP_eq_length.mpr (fun z hz =>
          decide_eq_true (h.symm ▸ List.mem_range.mp hz)),List.length_range]
        exact h.symm
  exact (List.Perm.countP_eq _ perm).trans key

theorem less_leader (perm : (l ++ x::v).Perm (List.range 12)) (ini : ∀ u ∈ l, u < x) :
    l.length + less x v = x := by
  have bound := List.mem_range.mp (perm.mem_iff.mp (List.mem_append.mpr
    (.inr (List.mem_cons_self (a:=x)))))
  have full := less_full perm bound.le
  simp only [less,List.countP_append,List.countP_cons,decide_eq_true_eq,lt_self_iff_false,
    ite_false,Nat.add_zero] at full
  rw [List.countP_eq_length.mpr (fun u hu => decide_eq_true (ini u hu))] at full
  exact full

theorem less_except (nd : l.Nodup) (small : ∀ u ∈ l, u+1 ≠ q → u < 5) :
    l.length ≤ less 5 l + 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons z l ih =>
    have nf := List.nodup_cons.mp nd
    have s (u) (m : u ∈ l) := small u (List.mem_cons_of_mem z m)
    by_cases e : z+1=q
    · have g : less 5 l = l.length := List.countP_eq_length.mpr (fun u m =>
        decide_eq_true (s u m (fun t => nf.1 ((show u = z by omega) ▸ m))))
      simp only [List.length_cons,less,List.countP_cons] at g ⊢
      omega
    · have h := small z List.mem_cons_self e
      have b := ih nf.2 s
      simp only [List.length_cons,less,List.countP_cons,decide_eq_true_eq,ite_eq_left h] at b ⊢
      omega

theorem held_cost (perm : (l ++ x::v).Perm (List.range 12)) (low : x < 5) :
    less 5 l + 1 + less x v ≤ 5 := by
  have full := less_full (x:=5) perm (by decide)
  have le := less_mono low.le v
  simp only [less,List.countP_append,List.countP_cons,decide_eq_true_eq,ite_eq_left low] at full le ⊢
  omega

theorem plain_cost (perm : (l ++ x::v).Perm (List.range 12))
    (ini : ∀ u ∈ l, u < 5) (low : x < 5) :
    less x v ≤ 5-(l.length+1) := by
  have cost := held_cost perm low
  have h : less 5 l = l.length := List.countP_eq_length.mpr (fun u m => decide_eq_true (ini u m))
  omega

def spent (q : Nat) : Nat := if q = 0 then 0 else 1

theorem Held.release (h : Held q (l++[x])) (perm : (l++x::v).Perm (List.range 12))
    (run : LowReach (l.length+1) v p q) :
    ∃ q', Held q' l ∧ spent q' = spent q ∧ LowReach l.length (x::v) p q' := by
  have nd := List.nodup_append.mp (perm.nodup_iff.mpr List.nodup_range)
  cases h with
  | plain m s =>
    have ini (u) (g : u ∈ l) := s u (List.mem_append_left _ g)
    have low := s x (List.mem_append_right _ List.mem_cons_self)
    exact ⟨q,.plain m ini,rfl,run.normal m (plain_cost perm ini low)⟩
  | extra a b c d s =>
    simp only [List.length_append,List.length_singleton] at c
    have ini (u) (g : u ∈ l) := s u (List.mem_append_left _ g)
    by_cases eq : x+1=q
    · have small (u) (m : u ∈ l) : u < 5 :=
        ini u m (fun k => nd.2.2 u m x List.mem_cons_self (by omega))
      have before (u) (m : u ∈ l) : u < x := by
        have := small u m
        have := List.length_pos_of_mem m
        omega
      have cost := less_leader perm before
      exact ⟨1,.plain (by decide) small,by simp [spent,show q ≠ 0 by omega],
        run.pay a (by omega) b (by omega) (by omega)⟩
    · have low := s x (List.mem_append_right _ List.mem_cons_self) eq
      have pend : q-1 ∈ l := by
        rw [List.mem_append,List.mem_singleton] at d
        exact d.resolve_right (by omega)
      have pos := List.length_pos_of_mem pend
      have cost := held_cost perm low
      have := less_except nd.1 ini
      exact ⟨q,.extra a b (.inl (by omega)) pend ini,rfl,
        run.keep pos (by omega) b (by omega)⟩

theorem Held.cross (h : Held 0 (l++[x]))
    (perm : (l++x::y::v).Perm (List.range 12))
    (run : LowReach (l.length+1) (y::v) p 0) (lt : x < y) :
    ∃ q', Held q' (l++[y]) ∧ spent q' = 1 ∧ LowReach (l.length+1) (x::v) p q' := by
  cases h with
  | extra a => omega
  | plain _ s =>
    have ini (u) (g : u ∈ l) := s u (List.mem_append_left _ g)
    have low := s x (List.mem_append_right _ List.mem_cons_self)
    have old := plain_cost perm ini low
    have e : less x (y::v) = less x v := by
      simp only [less,List.countP_cons,decide_eq_true_eq,
        ite_eq_right (Nat.not_lt.mpr lt.le),Nat.add_zero]
    rw [e] at old
    have step := run.low (by omega) lt (less_mono lt.le v) old
    have swapped : ((l++[x])++y::v).Perm (List.range 12) := by
      simpa only [List.append_assoc,List.singleton_append] using perm
    have size : (l++[x]).length = l.length+1 := by simp
    by_cases big : 5 ≤ y ∨ l.length = 0
    · have below (u) (m : u ∈ l++[x]) : u < y := by
        have := s u m
        rw [List.mem_append,List.mem_singleton] at m
        rcases m with m | rfl
        · have := List.length_pos_of_mem m
          omega
        · exact lt
      have cost := less_leader swapped below
      have bound := List.mem_range.mp (swapped.mem_iff.mp (List.mem_append.mpr
        (.inr (List.mem_cons_self (a:=y)))))
      rw [size] at cost
      rw [cost,ite_eq_left (by omega)] at step
      refine ⟨y+1,.extra (by omega) (by omega) ?_ ?_ ?_,by simp [spent],step⟩
      · simp only [List.length_append,List.length_singleton]
        omega
      · simp
      · intro u m ne
        rw [List.mem_append,List.mem_singleton] at m
        exact ini u (m.resolve_right (by omega))
    · have small : y < 5 := by omega
      have cost := held_cost swapped small
      have full : less 5 (l++[x]) = (l++[x]).length :=
        List.countP_eq_length.mpr (fun u m => decide_eq_true (s u m))
      rw [ite_eq_right (by omega)] at step
      refine ⟨1,.plain (by decide) ?_,rfl,step⟩
      intro u m
      rw [List.mem_append,List.mem_singleton] at m
      exact m.elim (ini u) (fun e => e ▸ small)

end H30.Wing
