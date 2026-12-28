module
public import H32.Project26
public import H32.Advance26
public import H32.Pad26
@[expose] public section

/-! Combine independent two-face bounds only after projecting three groups
on the same arcs. All mask tests retain the directions of the original
chronology. There is no assumption that the two windows coincide. -/
namespace H30.Chip
open H30.Cert.Sparse
variable {T U V l r a b c x y z u v w p q n m : Nat} {L M N : List Band}

theorem exact_cap {B : Board} (h : Certified B T []) (short : B.a<B.stop)
    (s : Covers B v m) : v < T := by
  obtain ⟨_,le,low|⟨_,mem,_⟩⟩ := h.sound short s
  · omega
  · contradiction

def excluded (xs ys zs : List Nat) :=
  xs.all fun i =>
    let mid := ys.filter fun j => !conflict 9 i j
    let last := zs.filter fun k => !conflict 9 k i
    mid.all fun j => last.all fun k => conflict 8 j k

def test (f : Nat) (L M N : List Band) :=
  L.all fun l => M.all fun m => N.all fun n =>
    decide (l.w+m.w+n.w<f) || excluded l.tags m.tags n.tags

theorem tested {f : Nat} (ok : test f L M N=true)
    (left : Result T L u a) (mid : Result U M v b) (last : Result V N w c)
    (high : f ≤ u+v+w) (l : T≤u) (m : U≤v) (r : V≤w)
    (ab : conflict 9 a b=false) (bc : conflict 8 b c=false) (ca : conflict 9 c a=false) :
    False := by
  obtain ⟨i,hi,ei,ai⟩ := left.resolve_left (not_lt.mpr l)
  obtain ⟨j,hj,ej,bj⟩ := mid.resolve_left (not_lt.mpr m)
  obtain ⟨k,hk,ek,ck⟩ := last.resolve_left (not_lt.mpr r)
  have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj) k hk
  have ex := (Bool.or_eq_true_iff.mp check).resolve_left (by rw [decide_eq_true_iff];omega)
  have edge := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ex a ai) b
    (List.mem_filter.mpr ⟨bj,by simp [ab]⟩)) c (List.mem_filter.mpr ⟨ck,by simp [ca]⟩)
  rw [bc] at edge
  contradiction

def EndCase (s i t j e k : Nat) : Prop :=
  ∀ {a b c x y z : Nat}, Covers ⟨8,9,9,e,k,t,j⟩ x a →
    Covers ⟨9,8,9,s,i,e,k⟩ y b → Covers ⟨9,9,8,t,j,s,i⟩ z c →
    conflict 9 a b=false → conflict 8 b c=false → conflict 9 c a=false →
    x≤26 → y≤31 → z≤31 → 87+i+j+k ≤ x+y+z → False

theorem endCase {s i t j e k : Nat}
    (one : Certified ⟨8,9,9,e,k,t,j⟩ T L)
    (two : Certified ⟨9,8,9,s,i,e,k⟩ U M)
    (three : Certified ⟨9,9,8,t,j,s,i⟩ V N)
    (fit : T+62≤87+i+j+k ∧ U+57≤87+i+j+k ∧ V+57≤87+i+j+k)
    (pass : test (87+i+j+k) L M N=true) :
    EndCase s i t j e k := by
  intro a b c x y z left mid last ab bc ca _ _ _ high
  obtain ⟨d,dx,dv⟩ := one.sound (by simp [Board.stop]) left
  obtain ⟨f,fy,fv⟩ := two.sound (by simp [Board.stop]) mid
  obtain ⟨g,gz,gv⟩ := three.sound (by simp [Board.stop]) last
  exact tested pass dv fv gv (by omega) (by omega) (by omega) (by omega) ab bc ca

structure Ends : Prop where
  all : EndCase 1 0 1 0 1 0
  a0 : EndCase 0 1 1 0 1 0
  a1 : EndCase 1 1 1 0 1 0
  b0 : EndCase 1 0 0 1 1 0
  b1 : EndCase 1 0 1 1 1 0
  c0 : EndCase 1 0 1 0 0 1
  c1 : EndCase 1 0 1 0 1 1

def NinePrices (l r : Nat) : Prop :=
  Certified ⟨9,l,r,0,4,0,4⟩ 33 [] ∧ Certified ⟨9,l,r,0,2,0,2⟩ 32 [] ∧
  Certified ⟨9,l,r,0,0,0,4⟩ 31 [] ∧ Certified ⟨9,l,r,0,4,0,0⟩ 31 []

structure Prices : Prop where
  one : Certified ⟨8,9,9,0,4,0,4⟩ 27 []
  two : NinePrices 8 9
  three : NinePrices 9 8

theorem eight {X Z : Plan26} (P : Prices) (small : X.r+Z.r≤3)
    (p : Covers (board26 8 9 9 X Z) x a) : x≤26 := by
  have := X.start
  have := Z.start
  exact Nat.le_of_lt_succ (exact_cap P.one (by decide)
    (p.pad (l:=4) (r:=4) (by simp only [board26];omega) (by simp only [board26];omega)))

theorem nine {X Z : Plan26} (P : NinePrices l r) (ok : l<32-r)
    (small : X.r+Z.r≤3) (p : Covers (board26 9 l r X Z) x a) :
    x≤32 ∧ (X.pos≤1 → Z.pos≤1 → x≤31) ∧ (X.pos=0 ∨ Z.pos=0 → x≤30) := by
  have := X.start
  have := Z.start
  unfold Plan26.pos Plan26.plus
  refine ⟨Nat.le_of_lt_succ (exact_cap (m:=a) P.1 ok ?_),?_,?_⟩
  · exact p.pad (l:=4) (r:=4) (by simp only [board26];omega) (by simp only [board26];omega)
  · intro q e
    exact Nat.le_of_lt_succ (exact_cap P.2.1 ok (p.pad (l:=2) (r:=2)
      (by simp only [board26];omega) (by simp only [board26];omega)))
  · rintro (q|q)
    · exact Nat.le_of_lt_succ (exact_cap P.2.2.1 ok (p.pad (l:=0) (r:=4)
        (by simp only [board26];omega) (by simp only [board26];omega)))
    · exact Nat.le_of_lt_succ (exact_cap P.2.2.2 ok (p.pad (l:=4) (r:=0)
        (by simp only [board26];omega) (by simp only [board26];omega)))

end H30.Chip
