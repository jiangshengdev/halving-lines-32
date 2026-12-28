module

-- Adapted from jiangshengdev/halving-lines-28 (4fa7f19), H28/Statement.lean by src/derive.py
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The problem is about finite sets in the actual real plane.  In general position each
line through two points has exactly one unordered pair of endpoints.
-/
namespace H30

abbrev Point := ℝ × ℝ

noncomputable section
open Finset

def det (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

@[simp] theorem det_self_left (a b : Point) : det a b a = 0 := by simp [det]
@[simp] theorem det_self_right (a b : Point) : det a b b = 0 := by unfold det; ring
@[simp] theorem det_diag (a c : Point) : det a a c = 0 := by simp [det]

theorem det_flip (a b c : Point) : det b a c = -det a b c := by unfold det; ring

def GeneralPosition (s : Finset Point) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c → det a b c ≠ 0

theorem GeneralPosition.mono {s t : Finset Point} (hs : GeneralPosition s) (ht : t ⊆ s) :
    GeneralPosition t :=
  fun a ha b hb c hc => hs a (ht ha) b (ht hb) c (ht hc)

def positive (s : Finset Point) (a b : Point) : ℕ :=
  (s.filter fun c => 0 < det a b c).card

def negative (s : Finset Point) (a b : Point) : ℕ :=
  (s.filter fun c => det a b c < 0).card

theorem flip_positive (s : Finset Point) (a b : Point) :
    positive s b a = negative s a b := by
  simp only [positive, negative, det_flip a b, neg_pos]

def Bisects (s : Finset Point) (a b : Point) : Prop :=
  positive s a b = 14 ∧ negative s a b = 14

instance (s : Finset Point) (a b : Point) : Decidable (Bisects s a b) :=
  by unfold Bisects; infer_instance

theorem bisects_symm (s : Finset Point) (a b : Point) :
    Bisects s a b ↔ Bisects s b a := by
  unfold Bisects
  rw [← flip_positive s a b, ← flip_positive s b a, and_comm]

@[simp] theorem not_bisects_diag (s : Finset Point) (a : Point) :
    ¬ Bisects s a a := by simp [Bisects, positive]

/-- The number of lines is half the number of ordered bisecting pairs. -/
def halvingCount (s : Finset Point) : ℕ :=
  (∑ a ∈ s, (s.filter (Bisects s a)).card) / 2

def Possible : Set ℕ :=
  {m | ∃ s : Finset Point, s.card = 30 ∧ GeneralPosition s ∧ halvingCount s = m}

end
end H30
