module

public import H30

@[expose] public section

/-! Odd-index shallow recursion and budget reduction for both enlarged bounds.
    Adapted from H30.Shallow and H30.Deep in this project. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

namespace Word
variable (w : Sweep s)
theorem s1 (n : s.card = 14) : 9 ≤ w.shallow 1 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have := T.shallow_charge (k:=1) (by omega)
  unfold shallow
  rw [T.total (sym_shallow _ _)]
  omega

theorem s3 (n : s.card = 17) : 30 ≤ w.shallow 3 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have h := T.recurrence_step (k:=3) (by omega) (by decide)
  simp only [Nat.reduceSub] at h
  have := T.inner.s1 (by rw [T.size,n])
  omega

theorem s5 (n : s.card = 20) : 63 ≤ w.shallow 5 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have h := T.recurrence_step (k:=5) (by omega) (by decide)
  simp only [Nat.reduceSub] at h
  have := T.inner.s3 (by rw [T.size,n])
  omega

theorem s7 (n : s.card = 23) : 109 ≤ w.shallow 7 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have h := T.recurrence_step (k:=7) (by omega) (by decide)
  simp only [Nat.reduceSub] at h
  have := T.inner.s5 (by rw [T.size,n])
  omega

theorem s9 (n : s.card = 26) : 170 ≤ w.shallow 9 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have h := T.recurrence_step (k:=9) (by omega) (by decide)
  simp only [Nat.reduceSub] at h
  have := T.inner.s7 (by rw [T.size,n])
  omega

theorem s11 (n : s.card = 29) : 246 ≤ w.shallow 11 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have h := T.recurrence_step (k:=11) (by omega) (by decide)
  simp only [Nat.reduceSub] at h
  have := T.inner.s9 (by rw [T.size,n])
  omega


variable (W : Window w.L)
private theorem four_gates32 {g : Nat} (pos : 1 ≤ g) (hi : g < 29) :
    hit (Shallow 29 11 g) + hit (g=13) + hit (g=14) + hit (g=15) + hit (g=16) =
      hit True := by
  unfold hit Shallow Budget.layer
  split <;> split <;> split <;> split <;> split <;> simp_all only [ite_true] <;> omega

theorem deep_tick32 (n : s.card = 29) (t : Nat) :
    w.event (Shallow s.card 11) t + w.gate 13 t + w.gate 14 t + w.gate 15 t + w.gate 16 t =
      w.event (fun _ => True) t := by
  by_cases h : ∃ x y, w.step t x y
  · obtain ⟨x,y,e⟩ := h
    have g := w.gate_range e
    rw [n] at g ⊢
    simp only [w.gate_of_step e,w.event_of_step e]
    exact four_gates32 g.1 g.2
  · unfold gate event
    simp only [w.score_idle h,Nat.add_zero]

theorem deep_total32 (n : s.card = 29) :
    w.shallow 11 + w.gates W 13 + w.gates W 14 + w.gates W 15 + w.gates W 16 = 406 := by
  have total := w.total_events
  rw [n] at total
  have h := W.sum_ext (f:=fun t => w.event (Shallow s.card 11) t + w.gate 13 t +
      w.gate 14 t + w.gate 15 t + w.gate 16 t) (g:=w.event (fun _ => True))
      (fun t _ => w.deep_tick32 n t)
  rw [W.sum_add,W.sum_add,W.sum_add,W.sum_add,w.sum_shallow,
    w.sum_event W (fun _ _ _ => Iff.rfl)] at h
  unfold gates
  omega


end Word

/-- Gate count summed over the three leg orientations. -/
def total3 (A B C : Leg s) (k : Nat) := A.gate k + B.gate k + C.gate k

/-- All remaining potential counterexamples. -/
structure Scene (r : Nat) (A B C : Leg s) : Prop extends Chain A B C where
  sizes : r = 12 ∨ r = 13
  size : s.card = 2*r+3
  low : total3 A B C r ≤ 11
  middle : total3 A B C (r+2) = 8*r-28
  many : 16*r-59 ≤ total3 A B C (r+1) + total3 A B C (r+2) + total3 A B C (r+3)

namespace Scene
variable (P : Scene r A B C)
include P

theorem rot : Scene r B C A := by
  obtain ⟨K,n,s',l,m,h⟩ := P
  unfold total3 at *
  exact ⟨K.rot,n,s',by unfold total3;omega,by unfold total3;omega,by unfold total3;omega⟩

theorem dual : Scene r A.rev C.rev B.rev := by
  obtain ⟨K,n,s',l,m,h⟩ := P
  refine ⟨K.dual,n,s',?_,?_,?_⟩ <;> simp only [total3,Leg.gate_rev] at * <;> omega

end Scene

namespace Word
variable (w : Sweep s) (W : Window w.L)

theorem scene30 (n : s.card = 27) (h : 68 ≤ w.gates W 14) :
    Scene 12 (w.leg₀ W) (w.leg₁ W) (w.leg₂ W) := by
  have := w.deep_total W n
  have := w.s10 n
  have := inner_upper w W n
  have := w.gates_separated W 14
  refine ⟨w.chain W,.inl rfl,n,?_,?_,?_⟩ <;>
    simp only [total3, w.all_gates, Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at * <;> omega

theorem scene32 (n : s.card = 29) (h : 76 ≤ w.gates W 15) :
    Scene 13 (w.leg₀ W) (w.leg₁ W) (w.leg₂ W) := by
  have := w.deep_total32 W n
  have := w.s11 n
  have := w.gate_lower W (k:=13) (by omega)
  have := w.gates_separated W 15
  refine ⟨w.chain W,.inr rfl,n,?_,?_,?_⟩ <;>
    simp only [total3, w.all_gates, Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at * <;> omega

theorem large30 (n : s.card = 30) (h : 71 ≤ w.count (fun g => g=15)) :
    ∃ T : Trim w, Scene 12 (T.inner.leg₀ T.W) (T.inner.leg₁ T.W) (T.inner.leg₂ T.W) := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  obtain ⟨eq,cap⟩ := T.central (m:=15) n (by decide)
  simp only [Nat.reduceSub] at eq
  exact ⟨T,T.inner.scene30 _ (by rw [T.size,n]) (by omega)⟩

theorem large32 (n : s.card = 32) (h : 79 ≤ w.count (fun g => g=16)) :
    ∃ T : Trim w, Scene 13 (T.inner.leg₀ T.W) (T.inner.leg₁ T.W) (T.inner.leg₂ T.W) := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  obtain ⟨eq,cap⟩ := T.central (m:=16) n (by decide)
  simp only [Nat.reduceSub] at eq
  exact ⟨T,T.inner.scene32 _ (by rw [T.size,n]) (by omega)⟩

end Word
end
end H30
