module
public import H32.Spots26
public import H32.Route26
@[expose] public section

/-! Chronological tokens. This is the copy construction of Sharp.SortCopy,
specialized to two active heights, with the run carried by each token. -/
namespace H30
noncomputable section
open Finset Chip
open scoped Classical
variable {α : Type} {s U : Finset α} {A B C : Leg s} {X Y Z : Plan26}
variable {t u g i j : Nat} {x y v w : α}

namespace Leg
variable (D : Leg s)

structure Written26 (U : Finset α) (lab : α → Nat) (emit : Nat → α → Token)
    (R : Token → Token → Prop) (t : Nat) (xs : List Token) : Prop where
  path : Commute.Walk U.card Token.i (D.state U lab 0) xs (D.state U lab t)
  order : xs.Pairwise R
  source : ∀ h ∈ xs, ∃ j x y, j<t ∧ D.step j x y ∧ x ∈ U ∧ y ∈ U ∧ h = emit j y

theorem copy_written26 (sub : U ⊆ s) (lab : α → Nat) (emit : Nat → α → Token) (R : Token → Token → Prop)
    (rise : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U → lab x < lab y)
    (slot : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U → (emit t y).i = D.prior U t y)
    (order : ∀ {t x y j v z}, D.step t x y → x ∈ U → y ∈ U →
        D.step j v z → v ∈ U → z ∈ U → t < j → R (emit t y) (emit j z)) :
    D.Written26 U lab emit R D.len (D.copyAt U emit D.len) := by
  refine along (Nat.zero_le D.len) (fun t => D.Written26 U lab emit R t (D.copyAt U emit t))
    ⟨.nil,.nil,by simp [copyAt]⟩ ?_
  intro t _ ht w
  by_cases picked : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U
  · obtain ⟨x,y,e,hx,hy⟩ := picked
    have a := D.state_step sub lab e hx hy (rise e hx hy)
    have last : Commute.Walk U.card Token.i (D.state U lab t) [emit t y] (D.state U lab (t+1)) := by
      rw [a.2.2.2]
      apply Commute.Walk.cons
      · rw [slot e hx hy];exact a.1
      · rw [slot e hx hy];exact a.2.1
      · rw [slot e hx hy];exact a.2.2.1
      · rw [slot e hx hy];exact .nil
    rw [D.copy_step emit e hx hy]
    refine ⟨w.path.append last,List.pairwise_append.mpr
      ⟨w.order,List.pairwise_singleton _ _,?_⟩,?_⟩
    · intro p hp q hq
      obtain ⟨j,u,v,jt,d,hu,hv,rfl⟩ := w.source p hp
      rw [List.mem_singleton.mp hq]
      exact order d hu hv e hx hy jt
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · obtain ⟨j,u,v,jt,d,hu,hv,eq⟩ := w.source p h
        exact ⟨j,u,v,by omega,d,hu,hv,eq⟩
      · exact ⟨t,x,y,by omega,e,hx,hy,List.mem_singleton.mp h⟩
  · rw [D.copy_idle emit picked]
    refine ⟨?_,w.order,?_⟩
    · rw [D.state_eq sub lab ht picked]
      exact w.path
    · intro p hp
      obtain ⟨j,u,v,jt,d,hu,hv,eq⟩ := w.source p hp
      exact ⟨j,u,v,by omega,d,hu,hv,eq⟩



def tag26 (U : Finset α) (s : Bool) (F : Plan26) (t : Nat) (y : α) : Token :=
  ⟨if s then 31-D.depth 11 U t y else D.depth 11 U t y, F.f t, D.prior U t y⟩

def silent26 (U : Finset α) (t : Nat) (y : α) : Token := ⟨15,0,D.prior U t y⟩

variable (F : Plan26) (sd : Bool)
theorem tag26_depth :
    Chip.depth (D.tag26 U sd F t y).c = D.depth 11 U t y := by
  have a := D.depth_le (r:=11) (t:=t) (U:=U) (y:=y)
  cases sd <;> simp only [Chip.depth,tag26,Bool.false_eq_true,ite_false,ite_true] <;>
    split <;> omega

theorem tag26_side : second (D.tag26 U sd F t y).c = sd := by
  have a := D.depth_le (r:=11) (t:=t) (U:=U) (y:=y)
  cases sd <;> simp [second,tag26] <;> omega

theorem tag26_agree (sub : U ⊆ s) (disj : Disjoint (D.home 11) U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (lo : 13 ≤ g) (hi : g ≤ 14) :
    Chip.depth (D.tag26 U sd F t y).c + (D.tag26 U sd F t y).i = g ↔ D.rank t y = g := by
  rw [D.tag26_depth]
  exact (D.depth_agree sub disj e hx hy (by omega) hi).symm

theorem tag26_live (sub : U ⊆ s) (disj : Disjoint (D.home 11) U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (h : live (D.tag26 U sd F t y)) : wide 11 (D.rank t y) := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true h
  have eq := (D.tag26_agree F sd sub disj e hx hy lo hi).mp rfl
  unfold wide
  omega

theorem tag26_left (sub : U ⊆ s) (disj : Disjoint (D.home 11) U) (o : Outward D U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (f : D.step u v w) (hv : v ∈ U) (hw : w ∈ U) (tu : t < u) :
    Token.early (D.tag26 U false F t y) (D.tag26 U false F u w) := by
  refine ⟨fun inv => .inr (D.depth_gap (r:=11) o e hx f hw tu inv),?_⟩
  intro a b
  have := D.depth_band sub disj e hx hy (D.tag26_live F false sub disj e hx hy a)
  have := D.depth_band sub disj f hv hw (D.tag26_live F false sub disj f hv hw b)
  have := o.monotone (11+2) tu.le f.1.le
  exact ⟨show D.depth 11 U t y ≤ D.depth 11 U u w by omega,fun _ => F.mono tu.le⟩

theorem tag26_right (sub : U ⊆ s) (disj : Disjoint (D.home 11) U) (o : Outward D.rev U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (f : D.step u v w) (hv : v ∈ U) (hw : w ∈ U) (tu : t < u) :
    Token.early (D.tag26 U true F t y) (D.tag26 U true F u w) := by
  have ue := f.1
  have lt : D.len-1-u < D.len-1-t := by omega
  constructor
  · intro inv
    change 31-D.depth 11 U u w < 31-D.depth 11 U t y at inv
    have h := D.rev.depth_gap (r:=11) o (D.back_step f) hw (D.back_step e) hx lt
    rw [D.flip_depth e hx hy,D.flip_depth f hv hw,(D.rev_offset e hx hy).2,
      (D.rev_offset f hv hw).2] at h
    exact .inl (h (by omega))
  · intro a b
    have := D.depth_band sub disj e hx hy (D.tag26_live F true sub disj e hx hy a)
    have := D.depth_band sub disj f hv hw (D.tag26_live F true sub disj f hv hw b)
    have mon := o.monotone (11+2) (show D.len-u ≤ D.len-t by omega) (by simp)
    rw [D.rev_front (by omega),D.rev_front (by omega),show D.len-(D.len-u)=u by omega,
      show D.len-(D.len-t)=t by omega] at mon
    exact ⟨show 31-D.depth 11 U t y ≤ 31-D.depth 11 U u w by omega,fun _ => F.mono tu.le⟩

end Leg
end
end H30
