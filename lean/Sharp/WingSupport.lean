module

public import Sharp.WingModel

@[expose] public section

/-! Complementation of distinct labels reverses every Lehmer digit.
The first two cut columns have a separate support bound for the
penalized score. The two initial vector entries need not be ordered. -/
namespace H30.Wing
open H30.Finite H28.Finite.Rank
variable {k a b c d i j q t p x y : Nat} {v w l r X Y : List Nat} {strict : Bool}


theorem less_complement (bound : x < k) (fresh : x ∉ v) (range : ∀ z ∈ v, z < k) :
    less (k-1-x) (complement k v) + less x v = v.length := by
  induction v with
  | nil => rfl
  | cons z v ih =>
    have a := range z List.mem_cons_self
    have n : x ≠ z := fun e => fresh (e ▸ List.mem_cons_self)
    have b := ih (fun m => fresh (List.mem_cons_of_mem _ m))
      (fun t m => range t (List.mem_cons_of_mem _ m))
    simp only [less,complement,List.map_cons,List.countP_cons,
      List.length_cons,decide_eq_true_eq] at b ⊢
    split <;> split <;> omega

theorem rank_complement (nd : v.Nodup) (range : ∀ z ∈ v, z < k) :
    rank (complement k v) + rank v = fact v.length - 1 := by
  induction v with
  | nil => rfl
  | cons z v ih =>
    obtain ⟨fresh,m⟩ := List.nodup_cons.mp nd
    have vr : ∀ x ∈ v, x < k := fun x h => range x (List.mem_cons_of_mem _ h)
    have lt := range z List.mem_cons_self
    have dig := less_complement lt fresh vr
    have prev := ih m vr
    have pos := fact_pos v.length
    have size : (complement k v).length = v.length := List.length_map (fun z : Nat => k-1-z)
    change rank ((k-1-z)::complement k v) + rank (z::v) = _
    rw [rank,rank,size,List.length_cons,fact,Nat.mul_succ]
    have h := congrArg (fun n => fact v.length * n) dig
    rw [Nat.mul_add] at h
    omega

theorem less_mono (xy : x ≤ y) (l : List Nat) : less x l ≤ less y l := by
  induction l with
  | nil => exact le_rfl
  | cons z l ih =>
    simp only [less,List.countP_cons,decide_eq_true_eq] at ih ⊢
    split <;> split <;> omega

theorem Support.sorted (ordered : v.Pairwise (· < ·)) : Support d c v := by
  induction v generalizing c with
  | nil => exact trivial
  | cons x v ih =>
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp ordered
    refine ⟨.inl ?_,ih ord⟩
    exact List.countP_eq_zero.mpr (fun z m e => Nat.lt_asymm (lt z m) (of_decide_eq_true e))

theorem Support.asc (supp : Support d c v) (swap : Asc v i w) (cap : c+i < d) :
    Support d c w := by
  cases swap with
  | @mk l r x y xy =>
    induction l generalizing c with
    | nil =>
      simp only [List.nil_append,Support,List.length_nil] at supp cap ⊢
      have a : less x (y::r) = less x r := by
        simp only [less,List.countP_cons,decide_eq_true_eq,
          ite_eq_right (Nat.not_lt.mpr xy.le),Nat.add_zero]
      have b : less y (x::r) = less y r + 1 := by
        simp only [less,List.countP_cons,decide_eq_true_eq,ite_eq_left xy]
      rw [b]
      have := less_mono xy.le r
      exact ⟨.inr (by omega),by omega,supp.2.2⟩
    | cons z l ih =>
      simp only [List.cons_append, Support, List.length_cons] at supp cap ⊢
      have eq : less z (l++x::y::r) = less z (l++y::x::r) :=
        List.Perm.countP_eq _ (List.Perm.append_left _ (.swap ..))
      rw [← eq]
      exact ⟨supp.1,ih supp.2 (by omega)⟩

theorem Support.digit (sup : Support d c (l ++ x::r)) :
    less x r = 0 ∨ c+l.length+1+less x r ≤ d := by
  induction l generalizing c with
  | nil => simpa using sup.1
  | cons z l ih =>
    rw [List.cons_append,Support] at sup
    have h := ih sup.2
    rw [List.length_cons]
    omega

theorem reserve_bound (k a : Nat) (X : List Nat) : reserve k a X ≤ 12-a := by
  unfold reserve
  split <;> omega

theorem Reach.cut_le (run : Reach k a X strict c v p q) : c ≤ 12-a := by
  induction run with
  | start => exact le_rfl
  | asc _ _ _ _ ih => exact ih
  | release _ _ _ ih => omega

theorem Reach.support (run : Reach k a X strict c v p q) (pos : 0 < c)
    (early : 12-a ≤ c+1) : Support (frontCap k X) c v := by
  induction run with
  | start => exact Support.sorted List.pairwise_lt_range.drop
  | @asc c v w p q q' j prev swap cap phase ih =>
    apply (ih pos early).asc swap
    rcases cap with no|good
    · omega
    unfold frontCap
    rcases (show 12-a-c=0 ∨ 12-a-c=1 by omega) with h|h <;> rw [h] at good <;> omega
  | @release c v p q x prev dig close ih =>
    have := reserve_bound k a X
    exact ⟨.inl (by omega), ih (by omega) (by omega)⟩

end H30.Wing
