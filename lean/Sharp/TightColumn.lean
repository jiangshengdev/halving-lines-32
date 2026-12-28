module

public import Sharp.TightSlots

@[expose] public section

/-! A monitor for a fixed shift d. At a band exchange of the outward
group, the column is d exactly when d + front 14 = 14. While checking
one column, state 2 of Rhythm must be followed by a center in that
column. A central step in a different color moves the cut permanently
or leaves its left slot outside the group. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

variable {U : Finset α} {d q : Nat}

def bandColumn (d : Nat) (l : List (Nat × Nat)) :=
  (l.filter (fun p => p.1 - p.2 == d)).map Prod.fst

@[simp] theorem bandColumn_reverse (d : Nat) (l : List (Nat × Nat)) :
    bandColumn d l.reverse = (bandColumn d l).reverse := by
  simp only [bandColumn,List.filter_reverse,List.map_reverse]

namespace Leg
variable (D : Leg s)

def recordAt (U : Finset α) (d t : Nat) := bandColumn d (D.trail U 12 t)

theorem record_step (o : Outward D U) (sub : U ⊆ s) (disj : Disjoint (D.home 12) U)
    (e : D.step t x y) (w : wide 12 (D.rank t y)) (d : Nat) :
    D.recordAt U d (t+1) = D.recordAt U d t ++
      (if y ∈ U ∧ d+D.front U 14 t = 14 then [D.rank t y] else []) := by
  unfold recordAt
  by_cases hy : y ∈ U
  · have hx := o e hy
    have a := D.depth_band sub disj e hx hy w
    have b := (D.depth_agree sub disj e hx hy (by have := w.1; omega) w.2).mp rfl
    have eq : D.rank t y - D.prior U t y = d ↔ d + D.front U 14 t = 14 := by
      simp only [Nat.reduceAdd] at a
      omega
    rw [D.trail_step _ e hx hy,ite_eq_left w]
    simp only [bandColumn,List.filter_append,List.map_append,List.filter_cons,
      List.filter_nil,beq_iff_eq,eq,hy,true_and]
    split <;> rfl
  · have off : ¬∃ u v, D.step t u v ∧ u ∈ U ∧ v ∈ U := by
      rintro ⟨u,v,f,_,m⟩
      exact hy ((D.single f e).2 ▸ m)
    rw [D.trail_idle _ off,ite_eq_right (fun h => hy h.1),List.append_nil]

structure Monitor (U : Finset α) (d t q : Nat) : Prop where
  valid : Rhythm (D.recordAt U d t) q
  early : 14 < d + D.front U 14 t → q = 0
  center : q = 1 → d + D.front U 14 t = 14 →
    D.holds U 13 t ∧ (D.locked t ∨ ¬D.holds U 14 t)
  side : q = 2 → d + D.front U 14 t = 14 ∧ ¬D.locked t ∧ D.holds U 14 t
  ready : d + D.front U 14 t = 14 → D.locked t → D.holds U 13 t → q = 1

theorem monitor_start (U : Finset α) (d : Nat) : D.Monitor U d 0 0 :=
  ⟨.nil,fun _ => rfl,fun h => (Nat.zero_ne_one h).elim,
    fun h => (Nat.ne_of_lt (by decide : 0 < 2) h).elim,
    fun _ h => (D.lock_start h).elim⟩

theorem monitor_quiet (bound : D.tight) (ht : t < D.len)
    (off : ∀ x y, D.step t x y → ¬wide 12 (D.rank t y))
    (h : D.Monitor U d t q) : D.Monitor U d (t+1) q := by
  have slots {k : Nat} (p : k=13 ∨ k=14) : D.holds U k (t+1) ↔ D.holds U k t := by
    apply D.slot_same ht
    intro u v e
    have := off u v e
    unfold wide at this
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [recordAt,D.quiet_trail off]
    exact h.valid
  · rw [D.quiet_front ht off]
    exact h.early
  · simp only [D.quiet_front ht off,D.tight_quiet bound ht off,slots (.inl rfl),slots (.inr rfl)]
    exact h.center
  · simp only [D.quiet_front ht off,D.tight_quiet bound ht off,slots (.inr rfl)]
    exact h.side
  · simp only [D.quiet_front ht off,D.tight_quiet bound ht off,slots (.inl rfl)]
    exact h.ready

theorem monitor_inactive (h : D.Monitor U d t q) (ne : d + D.front U 14 t ≠ 14)
    (f : D.front U 14 (t+1) = D.front U 14 t)
    (same : D.recordAt U d (t+1) = D.recordAt U d t) :
    D.Monitor U d (t+1) q := by
  refine ⟨same.symm ▸ h.valid,by rw [f]; exact h.early,?_,?_,?_⟩
  · rw [f]; exact fun _ a => (ne a).elim
  · exact fun e => (ne (h.side e).1).elim
  · rw [f]; exact fun a => (ne a).elim

end Leg
end
end H30
