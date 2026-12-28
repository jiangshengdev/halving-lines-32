module

public import Sharp.TightSpacing
public import Sharp.SortCopy

@[expose] public section

/-! The band language. State 0 is empty, 1 ends in a center and 2 ends in a
neighbor. The only accepting state for a full tight leg is 1. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

inductive Rhythm : List Nat → Nat → Prop where
  | nil : Rhythm [] 0
  | center {l q} : Rhythm l q → q ≠ 1 → Rhythm (l++[14]) 1
  | side {l g} : Rhythm l 1 → Leg.near g → Rhythm (l++[g]) 2

namespace Rhythm
variable {l v : List Nat} {q g : Nat}

theorem one : Rhythm [14] 1 := .center .nil (by decide)

theorem empty (h : Rhythm l 0) : l = [] := by cases h;rfl

theorem range (h : Rhythm l q) : q ≤ 2 := by cases h <;> decide

theorem extend (h : Rhythm l q) (p : Rhythm v 1) (n : Leg.near g) :
    Rhythm (v ++ g::l) (if q = 0 then 2 else q) := by
  induction h with
  | nil => exact p.side n
  | @center l q _ ne ih =>
    rw [← List.cons_append,← List.append_assoc]
    exact .center ih (by split <;> omega)
  | side _ h ih =>
    rw [← List.cons_append,← List.append_assoc]
    exact .side ih h

theorem mirrored (h : Rhythm l q) :
    (q = 1 → Rhythm l.reverse 1) ∧ (q = 2 → Rhythm (14::l.reverse) 1) := by
  induction h with
  | nil => exact ⟨by simp,by simp⟩
  | @center l q p n ih =>
    refine ⟨fun _ => ?_,by simp⟩
    rw [List.reverse_append]
    by_cases z : q = 0
    · subst q
      rw [p.empty]
      exact one
    · exact ih.2 (by have := p.range;omega)
  | side _ h ih =>
    refine ⟨by simp,fun _ => ?_⟩
    rw [List.reverse_append]
    exact (ih.1 rfl).extend one h

theorem reverse (h : Rhythm l 1) : Rhythm l.reverse 1 := h.mirrored.1 rfl

end Rhythm

namespace Leg
variable (D : Leg s) {U : Finset α}

def route (t : Nat) := (D.trail s 12 t).map Prod.fst

theorem quiet_trail (off : ∀ x y, D.step t x y → ¬wide 12 (D.rank t y)) (U : Finset α) :
    D.trail U 12 (t+1) = D.trail U 12 t := by
  by_cases h : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U
  · obtain ⟨x,y,e,hx,hy⟩ := h
    rw [D.trail_step _ e hx hy,ite_eq_right (off x y e),List.append_nil]
  · exact D.trail_idle _ h

theorem step_route (e : D.step t x y) (g : wide 12 (D.rank t y)) :
    D.route (t+1) = D.route t ++ [D.rank t y] := by
  unfold route
  rw [D.trail_step _ e (D.domain e.2.1).1 (D.domain e.2.1).2,ite_eq_left g,List.map_append]
  rfl

theorem tight_prefix (bound : D.tight) (ht : t ≤ D.len) :
    ∃ q, Rhythm (D.route t) q ∧ (q=1 ↔ D.locked t) := by
  refine along (Nat.zero_le t) (fun j => ∃ q, Rhythm (D.route j) q ∧ (q=1 ↔ D.locked j))
    ⟨0,.nil,iff_of_false (by decide) D.lock_start⟩ ?_
  rintro j _ lt ⟨q,p,r⟩
  by_cases h : ∃ x y, D.step j x y ∧ wide 12 (D.rank j y)
  · obtain ⟨x,y,e,g⟩ := h
    rw [D.step_route e g]
    by_cases n : D.rank j y = 14
    · rw [n]
      exact ⟨1,p.center (fun u => D.unlocked e n (r.mp u)),iff_of_true rfl (D.locks e n)⟩
    · have m : near (D.rank j y) := by unfold wide at g; unfold near; omega
      obtain ⟨a,b⟩ := D.tight_neighbor bound e m
      obtain rfl := r.mpr a
      exact ⟨2,p.side m,iff_of_false (by decide) b⟩
  · have off := fun x y (e : D.step j x y) g => h ⟨x,y,e,g⟩
    unfold route
    rw [D.quiet_trail off,D.tight_quiet bound (lt.trans_le ht) off]
    exact ⟨q,p,r⟩

theorem tight_route (bound : D.tight) : Rhythm (D.route D.len) 1 := by
  obtain ⟨q,p,h⟩ := D.tight_prefix bound le_rfl
  exact (h.mpr (D.lock_end bound)) ▸ p

end Leg
end
end H30
