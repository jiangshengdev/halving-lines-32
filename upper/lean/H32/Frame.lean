module
public import H32.HighGate
public import Sharp.Entry

@[expose] public section

/-! The 78 threshold. The same three legs carry the pole gaps and the
four-gate budget. We keep the full inequality for the tight cases. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {r : Nat}

/-- Two consequences of retaining one pole on this arc. -/
def high78 (A : Leg s) : Prop := A.gate 14 + 6 ≤ A.gate 15 ∧ 5 ≤ A.gate 16

structure Frame78 (r : Nat) (A B C : Leg s) : Prop extends Chain A B C where
  sizes : r = 13
  size : s.card = 2*r+3
  middle : 75 ≤ total3 A B C (r+2)
  many : 147 ≤ total3 A B C (r+1) + total3 A B C (r+2) + total3 A B C (r+3)
  cost : total3 A B C r + total3 A B C (r+1) + total3 A B C (r+2) +
    total3 A B C (r+3) ≤ 160
  high : high78 A ∧ high78 B ∧ high78 C

namespace Frame78
variable (P : Frame78 r A B C)
include P

theorem low : total3 A B C r ≤ 13 := by
  have := P.cost
  have := P.many
  omega

theorem rot : Frame78 r B C A := by
  obtain ⟨K,h,n,a,b,c,x,y,z⟩ := P
  refine ⟨K.rot,h,n,?_,?_,?_,y,z,x⟩ <;> unfold total3 at * <;> omega

theorem dual : Frame78 r A.rev C.rev B.rev := by
  obtain ⟨K,h,n,a,b,c,x,y,z⟩ := P
  refine ⟨K.dual,h,n,?_,?_,?_,?_⟩
  · simp only [total3,Leg.gate_rev] at *; omega
  · simp only [total3,Leg.gate_rev] at *; omega
  · simp only [total3,Leg.gate_rev] at *; omega
  · simp only [high78,Leg.gate_rev] at x y z ⊢
    exact ⟨x,z,y⟩

end Frame78

namespace Word
open H32.Retain
variable (w : Sweep s) (W : Window w.L)

theorem collect78 (n : s.card = 29) (h : 75 ≤ w.gates W 15)
    (a : span W.a W.b (w.gate 14) + 6 ≤ span W.a W.b (w.gate 15) ∧
      5 ≤ span W.a W.b (w.gate 16))
    (b : span (W.b+w.L) (W.c+w.L) (w.gate 14) + 6 ≤ span (W.b+w.L) (W.c+w.L) (w.gate 15) ∧
      5 ≤ span (W.b+w.L) (W.c+w.L) (w.gate 16))
    (c : span W.c (W.a+w.L) (w.gate 14) + 6 ≤ span W.c (W.a+w.L) (w.gate 15) ∧
      5 ≤ span W.c (W.a+w.L) (w.gate 16)) :
    Frame78 13 (w.leg₀ W) (w.leg₁ W) (w.leg₂ W) := by
  have := w.deep_total32 W n
  have := w.s11 n
  have sep := w.gates_separated W 15
  simp only [Nat.reduceAdd,Nat.reduceSub] at sep
  refine ⟨w.chain W,rfl,n,?_,?_,?_,?_,?_,?_⟩
  · simpa only [total3,w.all_gates] using h
  · simp only [total3,w.all_gates,Nat.reduceAdd]; omega
  · simp only [total3,w.all_gates,Nat.reduceAdd]; omega
  · unfold high78 Leg.gate Leg.count
    simp only [(w.leg₀ W).mass_forward rfl]
    exact a
  · unfold high78 Leg.gate Leg.count
    simp only [(w.leg₁ W).mass_forward rfl]
    exact b
  · unfold high78 Leg.gate Leg.count
    simp only [(w.leg₂ W).mass_forward rfl]
    exact c

theorem frame78 (n : s.card = 32) (ub : Thirty α)
    (high : 78 ≤ w.count (fun g => g=16)) :
    ∃ T : Trim w, Frame78 13 (T.inner.leg₀ T.W) (T.inner.leg₁ T.W) (T.inner.leg₂ T.W) := by
  obtain ⟨T,a,b,c⟩ := necessary78 w n ub high
  have hc := T.central (m:=16) n (by decide)
  change w.count (fun g => g=16) = _ + T.inner.gates T.W 15 ∧ _ at hc
  exact ⟨T,T.inner.collect78 _ (by rw [T.size,n]) (by omega) a b c⟩

end Word
end
end H30
