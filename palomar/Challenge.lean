module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

public section

open scoped Classical

/-- For 32 real planar points with no three collinear, the maximum number
of distinct affine lines with 15 points in each open half-plane is 77.
Lines are their zero sets. An integer configuration attains the maximum. -/
theorem PalomarH32.maximum :
    IsGreatest {p : ℕ | ∃ s : Finset (ℝ × ℝ), s.card = 32 ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
        (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) ≠ 0) ∧
      ∃ ls : Finset (Set (ℝ × ℝ)), ls.card = p ∧
        ∀ ℓ : Set (ℝ × ℝ), ℓ ∈ ls ↔
          ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
          ℓ = {x | A*x.1 + B*x.2 + C = 0} ∧
          (s.filter fun x => 0 < A*x.1 + B*x.2 + C).card = 15 ∧
          (s.filter fun x => A*x.1 + B*x.2 + C < 0).card = 15} 77 := by
  sorry
