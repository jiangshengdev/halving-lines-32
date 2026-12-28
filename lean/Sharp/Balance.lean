module

public import Sharp.DrySmall
public import Sharp.JoinFinal
public import Sharp.Bands

@[expose] public section

/-! Complete reduction of the universal assertion to a list of explicit
finite obligations. Separate modules provide the proofs of those fields. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}


structure Ledger : Prop where
  light : Dry.Core
  left : Dry.WCap 11 9 7 43
  mid : Dry.WCap 11 8 8 43
  boxes : ∀ w ∈ Budget.boxes, w.Sound
  small : Join.smallOK
  aligned : Join.selectedOK
  endcases : Join.terminalOK

def Balance (A B C : Leg s) : Prop :=
  total3 A B C 12 + A.volume 12 + B.volume 12 + C.volume 12 ≤ 144

theorem Balance.rot (h : Balance A B C) : Balance B C A := by
  unfold Balance total3 at *
  omega

theorem Balance.dual (h : Balance A B C) : Balance A.rev C.rev B.rev := by
  simp only [Balance,total3,Leg.volume,Leg.gate_rev] at *
  omega

theorem Word.balance (w : Sweep s) (W : Window w.L) (n : s.card = 27) :
    Balance (w.leg₀ W) (w.leg₁ W) (w.leg₂ W) := by
  have := w.deep_total W n
  have := w.s10 n
  have := w.all_gates W 12
  have := w.all_gates W 13
  have := w.all_gates W 14
  have := w.all_gates W 15
  simp only [Balance,total3,Leg.volume,Nat.reduceAdd]
  omega

theorem Ledger.exclude (D : Ledger) (P : Scene 12 A B C) (h : Balance A B C) : False := by
  obtain ⟨E,F,G,R,u,a,b⟩ := P.sorted30 (R:=Balance) h Balance.rot Balance.dual
  rcases Nat.eq_zero_or_pos (spare 12 E F G).card with z|z
  · exact R.no_free_small a b z D.light D.left D.mid
  · exact R.no_positive (Budget.bands_of_boxes s D.boxes) D.small D.aligned D.endcases u a b z

theorem Ledger.word (D : Ledger) (w : Sweep s) (n : s.card = 30) :
    w.count (fun g => g=15) ≤ 70 := by
  by_contra! h
  obtain ⟨T,P⟩ := w.large30 n h
  exact D.exclude P (T.inner.balance T.W (by rw [T.size,n]))

end
end H30
