module
public import H32.PoleGap
public import H30.Separation
@[expose] public section

/-! Arcwise consequences for the 32-label problem. -/
namespace H32.Retain
open H30
noncomputable section
variable {α : Type} {s : Finset α} {w : Sweep s}

def Strong (T : Trim w) (k i j : Nat) : Prop :=
  span i j (T.inner.gate 14) + (k+1) ≤ span i j (T.inner.gate 15) ∧
    k ≤ span i j (T.inner.gate 16)

def Three (T : Trim w) (k : Nat) : Prop :=
  Strong T k T.W.a T.W.b ∧ Strong T k (T.W.b+w.L) (T.W.c+w.L) ∧
    Strong T k T.W.c (T.W.a+w.L)

theorem arc (T : Trim w) {k i j : Nat} (n : s.card = 32)
    (high : 73 + k ≤ w.count (fun g => g=16)) (g : Gap T i j)
    (ij : i ≤ j) (short : j ≤ i + w.L) : Strong T k i j := by
  have c := T.central (m:=16) n (by decide)
  change w.count (fun g => g=16) = _ + T.inner.gates T.W 15 ∧ _ at c
  have sep := T.inner.separation ij short 15
  change span i j (T.inner.gate 15) ≤ span i j (T.inner.gate 14) +
    span i j (T.inner.gate 16) + 1 at sep
  unfold Strong Gap at *
  omega

theorem highGate (w : Sweep s) (n : s.card = 32) (ub : Thirty α)
    (k : Nat) (high : 73 + k ≤ w.count (fun g => g=16)) :
    ∃ T : Trim w, Three T k := by
  obtain ⟨T,a,b,c⟩ := select w n ub (by omega)
  exact ⟨T,arc T n high a T.W.ab T.W.short.1,
    arc T n high b (Nat.add_le_add_right T.W.bc w.L) T.W.short.2.1,
    arc T n high c T.W.ca T.W.short.2.2⟩

theorem necessary78 (w : Sweep s) (n : s.card = 32) (ub : Thirty α)
    (high : 78 ≤ w.count (fun g => g=16)) :
    ∃ T : Trim w, Three T 5 :=
  highGate w n ub 5 high

theorem necessary77 (w : Sweep s) (n : s.card = 32) (ub : Thirty α)
    (high : 77 ≤ w.count (fun g => g=16)) :
    ∃ T : Trim w, Three T 4 :=
  highGate w n ub 4 high

end
end H32.Retain
