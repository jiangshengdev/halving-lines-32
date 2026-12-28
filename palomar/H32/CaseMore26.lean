module
public import H32.Case26
@[expose] public section

/-! The last shape (8,8,10) is forced to have no switches. The maximum
on each of the three projected paths must then be attained. -/
namespace H30.Chip
open H30.Cert.Sparse

def EightMore (a b : Nat) : Prop :=
  Certified ⟨8,a,b,0,4,0,4⟩ 26 [] ∧
  Certified ⟨8,a,b,0,0,0,4⟩ 25 [] ∧ Certified ⟨8,a,b,0,4,0,0⟩ 25 []

structure PricesMore : Prop where
  left : EightMore 10 8
  mid : EightMore 8 10
  wide : Certified ⟨10,8,8,0,4,0,4⟩ 40 []
  once : Certified ⟨10,8,8,0,2,0,2⟩ 38 []

variable {X Y Z : Plan26} {a b c x y z d f : Nat}

theorem cap_more (p : EightMore d f) (good : d<32-f)
    (small : X.r+Y.r≤3) (left : Covers (board26 8 d f X Y) x a) :
    x≤25 ∧ (X.pos=0 ∨ Y.pos=0 → x≤24) := by
  have := X.start
  have := Y.start
  unfold Plan26.pos Plan26.plus
  refine ⟨Nat.le_of_lt_succ (exact_cap p.1 good
    (left.pad (l:=4) (r:=4) (by simp only [board26];omega) (by simp only [board26];omega))),?_⟩
  rintro (q|q)
  · exact Nat.le_of_lt_succ (exact_cap p.2.1 good (left.pad (l:=0) (r:=4)
      (by simp only [board26];omega) (by simp only [board26];omega)))
  · exact Nat.le_of_lt_succ (exact_cap p.2.2 good (left.pad (l:=4) (r:=0)
      (by simp only [board26];omega) (by simp only [board26];omega)))

def LastMore : Prop :=
  ∀ {a b c x y z : Nat}, Covers ⟨8,10,8,1,0,1,0⟩ x a →
    Covers ⟨8,8,10,1,0,1,0⟩ y b → Covers ⟨10,8,8,1,0,1,0⟩ z c →
    25≤x → 25≤y → 37≤z →
    conflict 10 a b=false → conflict 8 b c=false → conflict 8 c a=false → False

def clash_more (L M N : List Band) :=
  L.all fun l => M.all fun m => N.all fun n =>
    l.tags.all fun i => m.tags.all fun j => conflict 10 i j ||
      n.tags.all fun k => conflict 8 j k || conflict 8 k i

theorem last_more {L M N : List Band}
    (l : Certified ⟨8,10,8,1,0,1,0⟩ 25 L)
    (m : Certified ⟨8,8,10,1,0,1,0⟩ 25 M)
    (n : Certified ⟨10,8,8,1,0,1,0⟩ 37 N)
    (pass : clash_more L M N=true) : LastMore := by
  intro a b c x y z p q r lx ly lz ab bc ca
  obtain ⟨_,hx,xs⟩ := l.sound (by decide) p
  obtain ⟨_,hy,ys⟩ := m.sound (by decide) q
  obtain ⟨_,hz,zs⟩ := n.sound (by decide) r
  obtain ⟨i,hi,_,ai⟩ := xs.resolve_left (by omega)
  obtain ⟨j,hj,_,bj⟩ := ys.resolve_left (by omega)
  obtain ⟨k,hk,_,ck⟩ := zs.resolve_left (by omega)
  have tab := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pass i hi) j hj) k hk
  have first := List.all_eq_true.mp (List.all_eq_true.mp tab a ai) b bj
  rw [ab,Bool.false_or] at first
  have final := List.all_eq_true.mp first c ck
  simp [bc,ca] at final

theorem extra (prices : PricesMore) (last : LastMore)
    (left : Covers (board26 8 10 8 Z Y) x a)
    (mid : Covers (board26 8 8 10 X Z) y b)
    (right : Covers (board26 10 8 8 Y X) z c)
    (ab : conflict 10 a b=false) (bc : conflict 8 b c=false) (ca : conflict 8 c a=false)
    (turn : X.r+Y.r+Z.r≤3) (positive : X.pos+Y.pos+Z.pos≤3)
    (high : 87+(X.r+Y.r+Z.r)+3*(3-(X.pos+Y.pos+Z.pos)) ≤ x+y+z) : False := by
  obtain ⟨x1,x2⟩ := cap_more prices.left (by decide) (by omega) left
  obtain ⟨y1,y2⟩ := cap_more prices.mid (by decide) (by omega) mid
  have := X.start
  have := Y.start
  have := Z.start
  have z1 := exact_cap prices.wide (by decide) (right.pad (l:=4) (r:=4)
    (by simp only [board26];omega) (by simp only [board26];omega))
  have pos : 0<X.pos ∧ 0<Y.pos ∧ 0<Z.pos := by
    by_contra no
    have weak : x+y+z≤88 := by omega
    have r : X.r+Y.r+Z.r≤1 := by omega
    unfold Plan26.pos Plan26.plus at no positive high
    omega
  have px : X.pos=1 := by omega
  have py : Y.pos=1 := by omega
  have pz : Z.pos=1 := by omega
  unfold Plan26.pos Plan26.plus at px py pz
  have z2 := exact_cap prices.once (by decide) (right.pad (l:=2) (r:=2)
    (by simp only [board26];omega) (by simp only [board26];omega))
  have ex : X.s=1 ∧ X.r=0 := by omega
  have ey : Y.s=1 ∧ Y.r=0 := by omega
  have ez : Z.s=1 ∧ Z.r=0 := by omega
  simp only [board26,ex.1,ex.2,ey.1,ey.2,ez.1,ez.2] at left mid right
  exact last left mid right (by omega) (by omega) (by omega) ab bc ca

end H30.Chip
