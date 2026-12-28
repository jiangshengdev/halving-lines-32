module

-- Adapted from jiangshengdev/halving-lines-28 (4fa7f19), H28/Deep.lean by src/derive.py
public import H30.Shallow
public import H30.Separation
public import H30.Counting

@[expose] public section

/-! All the hypotheses of the four-gate budget follow from a 30-label sweep. -/
namespace H30
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α}

namespace Word
variable (w : Sweep s) (W : Window w.L)

private theorem four_gates {g : Nat} (pos : 1 ≤ g) (hi : g < 27) :
    hit (Shallow 27 10 g) + hit (g=12) + hit (g=13) + hit (g=14) + hit (g=15) =
      hit True := by
  unfold hit Shallow Budget.layer
  split <;> split <;> split <;> split <;> split <;> simp_all only [ite_true] <;> omega

theorem deep_tick (n : s.card = 27) (t : Nat) :
    w.event (Shallow s.card 10) t + w.gate 12 t + w.gate 13 t + w.gate 14 t + w.gate 15 t =
      w.event (fun _ => True) t := by
  by_cases h : ∃ x y, w.step t x y
  · obtain ⟨x,y,e⟩ := h
    have g := w.gate_range e
    rw [n] at g ⊢
    simp only [w.gate_of_step e,w.event_of_step e]
    exact four_gates g.1 g.2
  · unfold gate event
    simp only [w.score_idle h,Nat.add_zero]

theorem deep_total (n : s.card = 27) :
    w.shallow 10 + w.gates W 12 + w.gates W 13 + w.gates W 14 + w.gates W 15 = 351 := by
  have total := w.total_events
  rw [n] at total
  have h := W.sum_ext (f:=fun t => w.event (Shallow s.card 10) t + w.gate 12 t +
      w.gate 13 t + w.gate 14 t + w.gate 15 t) (g:=w.event (fun _ => True))
      (fun t _ => w.deep_tick n t)
  rw [W.sum_add,W.sum_add,W.sum_add,W.sum_add,w.sum_shallow,
    w.sum_event W (fun _ _ _ => Iff.rfl)] at h
  unfold gates
  omega

end Word

/-- Necessary conditions on the 27-label sweep, with the actual three arcs. -/
structure Critical (w : Sweep s) (W : Window w.L) : Prop where
  size : s.card = 27
  low : w.gates W 12 ≤ 9
  middle : w.gates W 14 = 69
  many : 135 ≤ w.gates W 13 + w.gates W 14 + w.gates W 15

theorem critical_inner {w : Sweep s} {W : Window w.L} (size : s.card = 27)
    (large : 69 ≤ w.gates W 14) :
    Critical w W ∧ w.shallow 10 = 207 ∧ w.gates W 12 = 9 ∧
      w.gates W 13 + w.gates W 15 = 66 := by
  have q := w.s10 size
  have total := w.deep_total W size
  have low := w.gate_lower W (k:=12) (by omega)
  have sep := w.gates_separated W 14
  simp only [Nat.reduceAdd,Nat.reduceSub] at sep
  exact ⟨⟨size,by omega,by omega,by omega⟩,by omega,by omega,by omega⟩

theorem critical_of_large (w : Sweep s) (n : s.card = 30)
    (large : 72 ≤ w.count (fun g => g=15)) :
    w.count (fun g => g=15) = 72 ∧ ∃ T : Trim w, Critical T.inner T.W ∧
      T.W.sum (T.dead (fun g => g=15)) = 3 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have size : T.core.card = 27 := by rw [T.size,n]
  obtain ⟨eq,cap⟩ := T.central (m:=15) n (by decide)
  simp only [Nat.reduceSub] at eq
  have h := (critical_inner (w:=T.inner) (W:=T.W) size (by omega)).1
  have m := h.middle
  exact ⟨by omega,T,h,by omega⟩

theorem Critical.population {w : Sweep s} {W : Window w.L} (C : Critical w W) :
    (w.stay₀ W 12).card + (w.stay₁ W 12).card + (w.stay₂ W 12).card = 27 := by
  have n := C.size
  obtain ⟨a,b⟩ := w.stay_budget W (k:=12) (by omega)
  have l := C.low
  omega

end
end H30
