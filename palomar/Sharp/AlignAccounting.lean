module

public import Sharp.AlignTransition

@[expose] public section

/-! Matching the actual chronological records and physical costs to the
labels carried by a transition. A low Z departure is detected even when
the crossing itself does not change the color configuration. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

open Align
variable {U V Z : Finset α}


namespace Leg
variable (D : Leg s)

def debit (Z : Finset α) := D.atom (fun x _ g => x ∈ Z ∧ g=12)
def swipe (Z : Finset α) := D.atom (fun x y g => 12 ≤ g ∧ g ≤ 15 ∧ x ∈ Z ∧ y ∈ Z)

theorem debit_all (Z : Finset α) :
    span 0 D.len (D.debit Z) = ∑ z ∈ Z, D.push z 12 :=
  (D.sum_by_push Z (fun _ _ g => g=12)).symm

theorem swipe_le (Z : Finset α) : span 0 D.len (D.swipe Z) ≤ D.zz Z := by
  rw [D.zz_internal]
  exact D.mass_mono fun _ h => ⟨h.2.2.1,h.2.2.2,trivial⟩

theorem trail_append (U : Finset α) (e : D.step t x y) :
    D.trail U 12 (t+1) = D.trail U 12 t ++
      if wide 12 (D.rank t y) ∧ x ∈ U ∧ y ∈ U then [(D.rank t y,D.prior U t y)] else [] := by
  by_cases h : x ∈ U ∧ y ∈ U
  · rw [D.trail_step _ e h.1 h.2]
    simp only [h,and_true]
  · have off : ¬∃ u v, D.step t u v ∧ u ∈ U ∧ v ∈ U := by
      rintro ⟨u,v,f,a,b⟩
      obtain ⟨rfl,rfl⟩ := D.single f e
      exact h ⟨a,b⟩
    rw [D.trail_idle _ off,ite_eq_right (fun k => h k.2),List.append_nil]

theorem hidden (bound : D.tight) (U V Z : Finset α) (ht : t < D.len)
    (off : ∀ x y, D.step t x y → ¬visible (D.rank t y)) :
    D.view U V Z (t+1) = D.view U V Z t ∧
    D.trail U 12 (t+1) = D.trail U 12 t ∧ D.trail V 12 (t+1) = D.trail V 12 t ∧
    D.mixedAt U V 12 t = 0 ∧ D.debit Z t = 0 ∧ D.swipe Z t = 0 := by
  have band : ∀ x y, D.step t x y → ¬wide 12 (D.rank t y) := by
    intro x y e
    have := off x y e
    unfold wide visible at *
    omega
  have eq (k : Nat) (lo : 12 ≤ k) (hi : k ≤ 15) :
      D.sight U V (t+1) k = D.sight U V t k := by
    apply D.sight_same U V ht
    intro x y e
    have := off x y e
    unfold visible at this
    omega
  have front : D.colors U V Z 12 (t+1) = D.colors U V Z 12 t := by
    by_cases h : ∃ x y, D.step t x y
    · obtain ⟨x,y,e⟩ := h
      exact D.colors_away _ _ _ e (by have := off x y e; unfold visible at this; omega)
    · simp only [colors,D.idle_front ht h]
  refine ⟨Frame.equal front (eq 12 (by decide) (by decide)) (eq 13 (by decide) (by decide))
    (eq 14 (by decide) (by decide)) (eq 15 (by decide) (by decide)) ?_,
    D.quiet_trail band _, D.quiet_trail band _, ?_, ?_, ?_⟩
  · simp only [view,D.tight_quiet bound ht band]
  · exact hit_no fun ⟨x,y,e,h,_⟩ => band x y e h
  · apply hit_no
    rintro ⟨x,y,e,_,h⟩
    exact off x y e (by unfold visible; omega)
  · apply hit_no
    rintro ⟨x,y,e,l,r,_⟩
    exact off x y e (by unfold visible;omega)

end Leg

namespace Scene
variable (P : Scene 12 A B C)
include P

theorem record_u (e : A.step t x y) (g : visible (A.rank t y)) :
    A.trail (B.home 12) 12 (t+1) = A.trail (B.home 12) 12 t ++
      (arrow A B C t x y).note (screen A B C t) .u := by
  rw [A.trail_append _ e]
  simp only [arrow,Edge.note,P.cut_eq e.1.le g.1 g.2,Count.get,Leg.colors,shade_u,
    A.prior_eq (B.home_sub _) (A.domain e.2.1).2,wide,Nat.reduceAdd,and_assoc]

theorem record_v (e : A.step t x y) (g : visible (A.rank t y)) :
    A.trail (C.home 12) 12 (t+1) = A.trail (C.home 12) 12 t ++
      (arrow A B C t x y).note (screen A B C t) .v := by
  rw [A.trail_append _ e]
  simp only [arrow,Edge.note,P.cut_eq e.1.le g.1 g.2,Count.get,Leg.colors,shade_v P.rot.disj,
    A.prior_eq (C.home_sub _) (A.domain e.2.1).2,wide,Nat.reduceAdd,and_assoc]

theorem edge_gain (e : A.step t x y) :
    A.mixedAt (B.home 12) (C.home 12) 12 t = (arrow A B C t x y).gain := by
  rw [A.mixed_step _ _ _ e]
  simp only [arrow,Edge.gain,shade_u,shade_v P.rot.disj,wide,Nat.reduceAdd,and_assoc,hit]

omit P in
theorem edge_debit (e : A.step t x y) (g : visible (A.rank t y)) :
    A.debit (spare 12 A B C) t = (arrow A B C t x y).low := by
  have u := shade_z (A.domain e.2.1).1 (A.home_away e g.1).1 (B:=B) (C:=C)
  rw [Leg.debit,A.atom_step e]
  simp only [arrow,Edge.low,u,hit,and_comm]
  split <;> simp

omit P in
theorem edge_ticket (e : A.step t x y) (g : visible (A.rank t y)) :
    A.swipe (spare 12 A B C) t = (arrow A B C t x y).ticket := by
  have u := shade_z (A.domain e.2.1).1 (A.home_away e g.1).1 (B:=B) (C:=C)
  have v := shade_z (A.domain e.2.1).2 (A.home_away e g.1).2 (B:=B) (C:=C)
  rw [Leg.swipe,A.atom_step e]
  simp only [arrow,Edge.ticket,u,v,hit]
  split <;> simp

end Scene
end
end H30
