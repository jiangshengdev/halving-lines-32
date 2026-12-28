module

public import Sharp.TightRhythm

@[expose] public section

/-! An outward group can only lose a member across the middle cut.
At a locked state, the left central slot came from the right in the
preceding center. At an unlocked state, the right slot must move to
the left in the next center. These facts force both neighboring
centers of an internal band neighbor to be internal too. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}


namespace Leg
variable (D : Leg s) {U : Finset α}

def holds (U : Finset α) (k t : Nat) := ∃ x ∈ U, D.rank t x = k

theorem at_slot (sub : U ⊆ s) (hz : z ∈ s) (eq : D.rank t z = k) :
    D.holds U k t ↔ z ∈ U := by
  refine ⟨?_,fun m => ⟨z,m,eq⟩⟩
  rintro ⟨u,m,p⟩
  have h : u = z := D.rank_inj t (sub m) hz (p.trans eq.symm)
  exact h ▸ m

theorem slot_same (ht : t < D.len)
    (off : ∀ u v, D.step t u v → D.rank t v ≠ k ∧ D.rank t v ≠ k+1) :
    D.holds U k (t+1) ↔ D.holds U k t := by
  simp only [holds,D.silent_slot ht off]

theorem tight_left (o : Outward D U) (sub : U ⊆ s) (active : D.locked t)
    (l : D.holds U 13 t) : D.holds U 14 t := by
  obtain ⟨_,x,y,_,e,py,px⟩ := active
  exact ⟨x,o e ((D.at_slot sub (D.domain e.2.1).2 py).mp l),px⟩

theorem tight_right (bound : D.tight) (o : Outward D U) (sub : U ⊆ s) (ht : t ≤ D.len)
    (free : ¬D.locked t) (h : D.holds U 14 t) : D.holds U 13 t := by
  suffices back : ∀ j i, i+j = D.len → ¬D.locked i → D.holds U 14 i → D.holds U 13 i by
    exact back (D.len-t) t (by omega) free h
  intro j
  induction j with
  | zero =>
    intro i eq n _
    rw [Nat.add_zero] at eq
    subst i
    exact (n (D.lock_end bound)).elim
  | succ j ih =>
    intro i eq n a
    have hi : i < D.len := by omega
    by_cases on : ∃ x y, D.step i x y ∧ wide 12 (D.rank i y)
    · obtain ⟨x,y,e,w⟩ := on
      by_cases m : D.rank i y = 14
      · have hy := (D.at_slot sub (D.domain e.2.1).2 m).mp a
        exact ⟨x,o e hy,by have := D.exchange e;omega⟩
      · have g : near (D.rank i y) := by unfold wide at w; unfold near;omega
        exact (n (D.tight_neighbor bound e g).1).elim
    · have off : ∀ x y, D.step i x y → ¬wide 12 (D.rank i y) := fun x y e g => on ⟨x,y,e,g⟩
      have quiet {k : Nat} (p : k=13 ∨ k=14) : D.holds U k (i+1) ↔ D.holds U k i := by
        apply D.slot_same hi
        intro u v e
        have := off u v e
        unfold wide at this
        omega
      exact (quiet (.inl rfl)).mp (ih (i+1) (by omega)
        (fun p => n ((D.tight_quiet bound hi off).mp p)) ((quiet (.inr rfl)).mpr a))

theorem near_front (e : D.step t x y) (g : D.rank t y ≠ 14) (U : Finset α) :
    D.front U 14 (t+1) = D.front U 14 t := by
  have p := D.front_step e U 14
  simp only [g,and_false,hit_no not_false,Nat.add_zero] at p
  exact p.symm

theorem near_slot (e : D.step t x y) (g : D.rank t y ≠ k) (h : D.rank t y ≠ k+1) :
    D.holds U k (t+1) ↔ D.holds U k t := by
  apply D.slot_same e.1
  intro u v f
  rw [(D.single f e).2]
  exact ⟨g,h⟩

theorem quiet_front (ht : t < D.len) (off : ∀ x y, D.step t x y → ¬wide 12 (D.rank t y))
    (U : Finset α) : D.front U 14 (t+1) = D.front U 14 t := by
  by_cases h : ∃ x y, D.step t x y
  · obtain ⟨x,y,e⟩ := h
    exact D.near_front e (by have := off x y e; unfold wide at this;omega) _
  · exact D.idle_front ht h _ _

end Leg
end
end H30
