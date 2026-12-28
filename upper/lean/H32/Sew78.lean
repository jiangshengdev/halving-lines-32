module
public import H32.Half78
@[expose] public section

/-! A chain with opposed seams is itself the restriction of a sweep.
Read the second leg in the opposite order at each time, without reversing
the direction of its clock. No leg is required to have positive length. -/
namespace H30.Sew78
noncomputable section
open Finset
variable {α : Type} {s : Finset α} {A B C : Leg s} {i j t u : Nat} {x y z p : α}

def path (A B C : Leg s) (t : Nat) (x y : α) : Prop :=
  if t ≤ A.len then A.R t x y else
  if t ≤ A.len+B.len then B.R (t-A.len) y x else C.R (t-(A.len+B.len)) x y

theorem first (h : i≤A.len) : path A B C i x y ↔ A.R i x y := by
  rw [path,ite_eq_left h]

variable (K : Chain A B C)
include K

theorem second (h : i≤B.len) : path A B C (A.len+i) x y ↔ B.R i y x := by
  by_cases f : i=0
  · subst i
    rw [Nat.add_zero,first le_rfl]
    exact K.ab x y
  rw [path,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem third (h : i≤C.len) : path A B C (A.len+B.len+i) x y ↔ C.R i x y := by
  by_cases f : i=0
  · subst i
    rw [Nat.add_zero,second K le_rfl]
    exact K.bc y x
  rw [path,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem finish (x y : α) :
    path A B C (A.len+B.len+C.len) x y ↔ path A B C 0 y x := by
  rw [third K le_rfl,first (Nat.zero_le _)]
  exact K.ca x y

theorem positive (size : 2≤s.card) : 0<A.len+B.len+C.len := by
  by_contra! h
  obtain ⟨a,ma,b,mb,ne⟩ := one_lt_card.mp size
  have f := finish K a b
  rw [show A.len+B.len+C.len=0 by omega,first (Nat.zero_le _),first (Nat.zero_le _)] at f
  rcases A.total 0 ma mb ne with ab|ba
  · exact A.asymm ab (f.mp ab)
  · exact A.asymm ba (f.mpr ba)

omit K in
theorem stepA (h : i<A.len) : Switch (path A B C) i x y ↔ A.step i x y := by
  rw [Switch,first h.le,first (Nat.succ_le_of_lt h),Leg.step,and_iff_right h]

theorem stepB (h : i<B.len) : Switch (path A B C) (A.len+i) x y ↔ B.step i y x := by
  rw [Switch,Nat.add_assoc,second K h.le,second K (Nat.succ_le_of_lt h),Leg.step,and_iff_right h]

theorem stepC (h : i<C.len) : Switch (path A B C) (A.len+B.len+i) x y ↔ C.step i x y := by
  rw [Switch,Nat.add_assoc (A.len+B.len),third K h.le,third K (Nat.succ_le_of_lt h),Leg.step,and_iff_right h]

theorem single (h : t<A.len+B.len+C.len) (e : Switch (path A B C) t x y)
    (f : Switch (path A B C) t z p) : x=z ∧ y=p := by
  by_cases a : t<A.len
  · exact A.single ((stepA a).mp e) ((stepA a).mp f)
  by_cases b : t<A.len+B.len
  · rw [show t=A.len+(t-A.len) by omega,stepB K (by omega)] at e f
    exact (B.single e f).symm
  rw [show t=A.len+B.len+(t-(A.len+B.len)) by omega,stepC K (by omega)] at e f
  exact C.single e f

omit K in
theorem leg_time (D : Leg s) (e : D.step i x y ∨ D.step i y x)
    (f : D.step j x y ∨ D.step j y x) : i=j := by
  rcases e with e|e <;> rcases f with f|f
  · exact D.unique e f
  · exact (D.asymm (D.before e (Nat.zero_le _)) (D.before f (Nat.zero_le _))).elim
  · exact (D.asymm (D.before e (Nat.zero_le _)) (D.before f (Nat.zero_le _))).elim
  · exact D.unique e f

def AtLeg (D : Leg s) (x y : α) (t d : Nat) : Prop :=
  ∃ i, t=d+i ∧ (D.step i x y ∨ D.step i y x)

theorem cases_step (h : t<A.len+B.len+C.len)
    (e : Switch (path A B C) t x y ∨ Switch (path A B C) t y x) :
    AtLeg A x y t 0 ∨ AtLeg B x y t A.len ∨ AtLeg C x y t (A.len+B.len) := by
  by_cases a : t<A.len
  · rw [stepA a,stepA a] at e
    exact .inl ⟨_,(Nat.zero_add _).symm,e⟩
  by_cases b : t<A.len+B.len
  · have bt : t=A.len+(t-A.len) := by omega
    rw [bt,stepB K (by omega),stepB K (by omega)] at e
    exact .inr (.inl ⟨_,bt,e.symm⟩)
  have ct : t=A.len+B.len+(t-(A.len+B.len)) := by omega
  rw [ct,stepC K (by omega),stepC K (by omega)] at e
  exact .inr (.inr ⟨_,ct,e⟩)

theorem once (ht : t<A.len+B.len+C.len) (hu : u<A.len+B.len+C.len)
    (e : Switch (path A B C) t x y)
    (f : Switch (path A B C) u x y ∨ Switch (path A B C) u y x) : t=u := by
  rcases cases_step K ht (.inl e) with ⟨i,rfl,a⟩|⟨i,rfl,a⟩|⟨i,rfl,a⟩ <;>
    rcases cases_step K hu f with ⟨j,rfl,b⟩|⟨j,rfl,b⟩|⟨j,rfl,b⟩
  · rw [leg_time A a b]
  · exact ((K.one ⟨i,a⟩).1 ⟨j,b⟩).elim
  · exact ((K.one ⟨i,a⟩).2 ⟨j,b⟩).elim
  · exact ((K.one ⟨j,b⟩).1 ⟨i,a⟩).elim
  · rw [leg_time B a b]
  · exact ((K.rot.one ⟨i,a⟩).1 ⟨j,b⟩).elim
  · exact ((K.one ⟨j,b⟩).2 ⟨i,a⟩).elim
  · exact ((K.rot.one ⟨j,b⟩).1 ⟨i,a⟩).elim
  · rw [leg_time C a b]

def half (K : Chain A B C) (size : 2≤s.card) : Half78 s where
  L := A.len+B.len+C.len
  length := positive K size
  F := path A B C
  F_domain := by
    intro t x y e
    unfold path at e
    split_ifs at e
    · exact A.domain e
    · exact (B.domain e).symm
    · exact C.domain e
  F_asymm := by
    intro t x y e f
    unfold path at e f
    split_ifs at e f
    · exact A.asymm e f
    · exact B.asymm e f
    · exact C.asymm e f
  F_trans := by
    intro t x y z e f
    unfold path at e f ⊢
    split_ifs at e f ⊢
    · exact A.trans e f
    · exact B.trans f e
    · exact C.trans e f
  F_total := by
    intro t x y hx hy ne
    unfold path
    split_ifs
    · exact A.total _ hx hy ne
    · exact B.total _ hy hx ne.symm
    · exact C.total _ hx hy ne
  finish := finish K
  single h := single K h
  once h u := once K h u

end
end H30.Sew78
