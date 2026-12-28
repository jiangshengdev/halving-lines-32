module

public import Sharp.AlignEndpoint

@[expose] public section

/-! Physical changes at the five observable cuts. At cut 12 the departing
label is available in the left reservoir. At cut 16 the entering label
comes from outside all four visible slots and the left reservoir. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

open Align
variable {U V Z : Finset α}


def arrow (A B C : Leg s) (t : Nat) (x y : α) : Edge :=
  ⟨A.rank t y, shade (B.home 12) (C.home 12) x, shade (B.home 12) (C.home 12) y⟩

def visible (g : Nat) := 12 ≤ g ∧ g ≤ 16

namespace Leg
variable (D : Leg s)

theorem front_positive (hx : x ∈ U) (lt : D.rank t x < k) : 0 < D.front U k t :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,lt⟩⟩

theorem front_missing (hy : y ∈ U) (eq : D.rank t y = k) : D.front U k t < U.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => Nat.ne_of_lt (mem_filter.mp (h hy)).2 eq⟩

theorem sight_step (us : U ⊆ s) (vs : V ⊆ s) (e : D.step t x y) (k : Nat) :
    D.sight U V (t+1) k =
    if D.rank t y = k then shade U V x
    else if D.rank t y = k+1 then shade U V y else D.sight U V t k := by
  have a := D.exchange e
  split
  · exact D.sight_at us vs (D.domain e.2.1).1 (by omega)
  split
  · exact D.sight_at us vs (D.domain e.2.1).2 (by omega)
  · exact D.sight_away _ _ e (by omega) (by omega)

theorem phase_move (tight : D.tight) (e : D.step t x y) :
    decide (D.locked (t+1)) =
      if D.rank t y = 14 then true
      else if D.rank t y = 13 ∨ D.rank t y = 15 then false else decide (D.locked t) := by
  split
  · rename_i g; exact decide_eq_true (D.locks e g)
  split
  · rename_i g; exact decide_eq_false (D.tight_neighbor tight e g).2
  · have h : ∀ u v, D.step t u v → ¬wide 12 (D.rank t v) := by
      intro u v f
      rw [(D.single f e).2]
      unfold wide;omega
    simp only [D.tight_quiet tight e.1 h]

end Leg

namespace Scene
variable (P : Scene 12 A B C)
include P

theorem screen_left (e : A.step t x y) (g : A.rank t y = 12) :
    0 < (screen A B C t).p.get (shade (B.home 12) (C.home 12) x) := by
  have lt : A.rank t x < 12 := by have := A.exchange e;omega
  change 0 < (A.colors (B.home 12) (C.home 12) (spare 12 A B C) 12 t).get _
  cases h : shade (B.home 12) (C.home 12) x with
  | u => exact A.front_positive (shade_u.mp h) lt
  | v => exact A.front_positive ((shade_v P.rot.disj).mp h) lt
  | z => exact A.front_positive ((shade_z (A.domain e.2.1).1 (A.home_away e g.ge).1).mp h) lt

theorem screen_right (e : A.step t x y) (g : A.rank t y = 16) :
    ((screen A B C t).cut 16).get (shade (B.home 12) (C.home 12) y) <
      (palette A B C).get (shade (B.home 12) (C.home 12) y) := by
  rw [P.cut_eq e.1.le (by decide) le_rfl]
  cases h : shade (B.home 12) (C.home 12) y with
  | u => exact A.front_missing (shade_u.mp h) g
  | v => exact A.front_missing ((shade_v P.rot.disj).mp h) g
  | z =>
    have out := (A.home_away (r:=12) e (by omega)).2
    exact A.front_missing ((shade_z (A.domain e.2.1).2 out).mp h) g

theorem legal_move (bound : A.tight) (e : A.step t x y) (g : visible (A.rank t y)) :
    (arrow A B C t x y).legal (palette A B C) (screen A B C t) = true := by
  have p := (A.exchange e).1
  have l (k : Nat) (a : A.rank t x = k) :=
    A.sight_at (B.home_sub 12) (C.home_sub 12) (A.domain e.2.1).1 a
  have h (k : Nat) (a : A.rank t y = k) :=
    A.sight_at (B.home_sub 12) (C.home_sub 12) (A.domain e.2.1).2 a
  unfold visible at g
  simp only [arrow,Edge.legal,decide_eq_true_eq,Bool.and_eq_true,P.shade_order e,true_and]
  have cases : A.rank t y = 12 ∨ A.rank t y = 13 ∨ A.rank t y = 14 ∨
      A.rank t y = 15 ∨ A.rank t y = 16 := by omega
  rcases cases with a|a|a|a|a
  · have b := P.screen_left e a
    simp only [a,Bool.and_eq_true]
    exact ⟨beq_iff_eq.mpr (h 12 a).symm,decide_eq_true b⟩
  · have b := (A.tight_neighbor bound e (.inl a)).1
    simp only [a,screen,Leg.view,l 12 (by omega),h 13 a,beq_self_eq_true,
      decide_eq_true b,Bool.and_self]
  · have b := A.unlocked e a
    simp only [a,screen,Leg.view,l 13 (by omega),h 14 a,beq_self_eq_true,
      decide_eq_false b,Bool.not_false,Bool.and_self]
  · have b := (A.tight_neighbor bound e (.inr a)).1
    simp only [a,screen,Leg.view,l 14 (by omega),h 15 a,beq_self_eq_true,
      decide_eq_true b,Bool.and_self]
  · have b := P.screen_right e a
    simp only [a,Bool.and_eq_true]
    exact ⟨beq_iff_eq.mpr (l 15 (by omega)).symm,decide_eq_true b⟩

theorem screen_transfer (e : A.step t x y) :
    A.colors (B.home 12) (C.home 12) (spare 12 A B C) 12 (t+1) =
    if A.rank t y = 12 then (A.colors (B.home 12) (C.home 12) (spare 12 A B C) 12 t).transfer
      (shade (B.home 12) (C.home 12) x) (shade (B.home 12) (C.home 12) y)
    else A.colors (B.home 12) (C.home 12) (spare 12 A B C) 12 t := by
  split
  · rename_i g
    have a := A.home_away e g.ge
    simp only [Leg.colors,Count.transfer,A.front_transfer _ e g,
      mark_hit shade_u,mark_hit (shade_v P.rot.disj),
      mark_hit (shade_z (A.domain e.2.1).1 a.1),mark_hit (shade_z (A.domain e.2.1).2 a.2)]
  · rename_i g
    exact A.colors_away _ _ _ e g

theorem screen_move (bound : A.tight) (e : A.step t x y) (g : visible (A.rank t y)) :
    screen A B C (t+1) = (arrow A B C t x y).next (screen A B C t) := by
  unfold visible at g
  have cases : A.rank t y = 12 ∨ A.rank t y = 13 ∨ A.rank t y = 14 ∨
      A.rank t y = 15 ∨ A.rank t y = 16 := by omega
  simp only [screen,Leg.view,A.sight_step (B.home_sub _) (C.home_sub _) e,
    P.screen_transfer e,A.phase_move bound e,arrow,Edge.next]
  rcases cases with a|a|a|a|a <;> rw [a] <;> rfl

end Scene
end
end H30
