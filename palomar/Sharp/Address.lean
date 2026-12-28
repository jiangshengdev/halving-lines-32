module

public import Sharp.Page
public import Mathlib.Tactic.Convert

@[expose] public section

/-! Locate a genuine ascending exchange in the complete paged rank space.
The two high digits have explicit formulas. The remaining moves use
the same 10!-periodic guards within their own page. -/
namespace H30.Cert
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {n k j i a b u h c d t r e z : Nat} {x y v w : List Nat}


inductive Address (k : Nat) : Nat → Nat → Nat → Prop where
  | inner (p) {v w : List Nat} {i : Nat} (dom : p < blocks k)
      (sw : Asc v i w) (len : v.length = min k 10) (t : Nat) (et : t = v.length - i) (lo : t < 10) :
      Address k t (width*p+rank v) (width*p+rank w)
  | next (p a b d : Nat) (dom : 11*p+a < blocks k)
      (le : a ≤ b) (hb : b < 10) (hd : d < subWidth) :
      Address k 10 (width*(11*p+a)+(subWidth*b+d))
                   (width*(11*p+(b+1))+(subWidth*a+d))
  | first (a b d : Nat) (dom : 11*a+b < blocks k)
      (le : a ≤ b) (hb : b < 11) (hd : d < width) :
      Address k 11 (width*(11*a+b)+d) (width*(11*(b+1)+a)+d)

private theorem fact_dvd (n m : Nat) : fact m ∣ fact (n+m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,fact]
    exact Nat.dvd_mul_right_of_dvd ih _

theorem rank_join (l : List Nat) (h : v.Perm w) :
    ∃ p, rank (l++v) = fact v.length*p + rank v ∧
         rank (l++w) = fact v.length*p + rank w := by
  induction l with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons x l ih =>
    obtain ⟨p,hv,hw⟩ := ih
    obtain ⟨m,hm⟩ := fact_dvd l.length v.length
    have he : less x (l++v) = less x (l++w) := List.Perm.countP_eq _ (h.append_left l)
    refine ⟨m*less x (l++v)+p,?_,?_⟩
    · rw [List.cons_append,rank,hv,List.length_append,hm,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    · rw [List.cons_append,rank,hw,List.length_append,← h.length_eq,hm,Nat.mul_add,Nat.mul_assoc,
          Nat.add_assoc,he]

theorem inner_loc {l r : List Nat} {x y : Nat} (xy : x < y)
    (len : (l++x::y::r).length = k) (small : k ≤ 12) (h : r.length + 1 < 10) :
    Address k (r.length+1) (rank (l++x::y::r)) (rank (l++y::x::r)) := by
  have n := len
  simp only [List.length_append,List.length_cons] at n
  by_cases short : k ≤ 10
  · have m := Address.inner (k:=k) 0 (by simp [blocks,short]) (Asc.mk l r xy)
        (by rw [len,Nat.min_eq_left short]) (r.length+1) (by omega) h
    simpa using m
  let a := l.take (k-10)
  let b := l.drop (k-10)
  let V := b ++ x::y::r
  let W := b ++ y::x::r
  have pair : Asc V (b.length+1) W := .mk b r xy
  have nb : b.length = l.length-(k-10) := List.length_drop
  have nv : V.length = 10 := by
    simp only [V,List.length_append,List.length_cons];omega
  have av : l++x::y::r = a++V := by rw [← List.take_append_drop (k-10) l,List.append_assoc]
  have aw : l++y::x::r = a++W := by rw [← List.take_append_drop (k-10) l,List.append_assoc]
  obtain ⟨p,hv,hw⟩ := rank_join a pair.perm
  rw [nv,show fact 10 = width from rfl] at hv hw
  have dom : p < blocks k := by
    have bound := rank_lt (l++x::y::r)
    rw [len,av,hv,← length_eqn small,size_hi (by omega),Nat.mul_comm (blocks k)] at bound
    exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_right _ _).trans_lt bound)
  rw [av,aw,hv,hw]
  exact .inner p dom pair (by omega) _ (by omega) h

private theorem less_up {x y : Nat} (xy : x < y) (r : List Nat) : less x r ≤ less y r := by
  induction r with
  | nil => exact le_rfl
  | cons z r ih =>
    simp only [less,List.countP_cons,decide_eq_true_eq] at ih ⊢
    split <;> split <;> omega

theorem addr (sw : Asc v i w) (len : v.length = k) (small : k ≤ 12) :
    Address k (k-i) (rank v) (rank w) := by
  cases sw with
  | @mk l r x y xy =>
    have e := len
    simp only [List.length_append,List.length_cons] at e
    rw [show k-(l.length+1) = r.length+1 by omega]
    by_cases low : r.length+1 < 10
    · exact inner_loc xy len small low
    let a := less x r
    let b := less y r
    have le : a ≤ b := less_up xy r
    have bound : b ≤ r.length := List.countP_le_length
    have hx : less x (y::r) = a := by
      simp [less,a,Nat.not_lt_of_ge xy.le]
    have hy : less y (x::r) = b+1 := by simp [less,b,xy]
    have h₁ : rank (x::y::r) = fact (r.length+1)*a+(fact r.length*b+rank r) := by
      rw [rank,rank,hx,List.length_cons]
    have h₂ : rank (y::x::r) = fact (r.length+1)*(b+1)+(fact r.length*a+rank r) := by
      rw [rank,rank,hy,List.length_cons]
    obtain h|h : r.length=9 ∨ r.length=10 := by omega
    · obtain ⟨p,hv,hw⟩ := rank_join l (List.Perm.swap y x r)
      have smallr := rank_lt r
      rw [h] at smallr
      have bound := rank_lt (l++x::y::r)
      rw [len,← length_eqn small,size_hi (by omega),hv] at bound
      simp only [h₁,h₂,List.length_cons,h,show fact 11 = 39916800 from rfl,
        show fact 10 = 3628800 from rfl,show fact 9 = 362880 from rfl,width] at hv hw bound smallr
      have dom : 11*p+a < blocks k := by omega
      rw [hv,hw]
      have A := Address.next (k:=k) p a b (rank r) dom le (by omega) smallr
      unfold width subWidth at A
      convert A using 1 <;> omega
    · have nil : l=[] := List.eq_nil_of_length_eq_zero (by omega)
      subst l
      simp only [List.nil_append,h₁,h₂,h,Nat.reduceAdd]
      have dom : 11*a+b < blocks k := by
        rw [show k=12 by omega];change 11*a+b < 132;omega
      have A := Address.first (k:=k) a b (rank r) dom le (by omega)
        (by have := rank_lt r;rw [h] at this; exact this)
      change Address k 11 (39916800*a+(3628800*b+rank r))
                          (39916800*(b+1)+(3628800*a+rank r))
      unfold width at A
      convert A using 1 <;> omega
end H30.Cert
