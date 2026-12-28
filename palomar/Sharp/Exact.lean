module

public import Sharp.AllPrices
public import H30.Lower70

@[expose] public section

/-! The exact maximum. Only the lower bound uses the integer configuration
of Adam Henriksson. The upper bound starts with an arbitrary reversal word. -/
namespace H30
open scoped Classical

theorem real_upper70 (s : Finset Point) (n : s.card = 30) (gp : GeneralPosition s) :
    halvingCount s ≤ 70 := by
  obtain ⟨w,h⟩ := real_to_word s n gp
  exact h.trans_le (word_upper70 w n)

theorem lines_upper70 (s : Finset Point) (n : s.card = 30) (gp : GeneralPosition s) :
    (halvingLines s).card ≤ 70 := by
  rw [line_count s gp]
  exact real_upper70 s n gp

theorem exact_lines : IsGreatest LinePossible 70 := by
  refine ⟨lower70,?_⟩
  rintro _ ⟨s,n,gp,rfl⟩
  exact lines_upper70 s n gp

theorem exact_pairs : IsGreatest Possible 70 := by
  rw [← line_possible]
  exact exact_lines

/-- The same bound is sharp even among all reduced allowable words.
The realizing word comes from the lower-bound point set. -/
theorem exact_words : IsGreatest
    {p : ℕ | ∃ (α : Type) (s : Finset α) (w : Sweep s),
      s.card = 30 ∧ w.count (fun g => g=15) = p} 70 := by
  constructor
  · obtain ⟨s,n,gp,h⟩ := exact_pairs.1
    obtain ⟨w,eq⟩ := real_to_word s n gp
    exact ⟨Point,s,w,n,eq.symm.trans h⟩
  · rintro _ ⟨α,s,w,n,rfl⟩
    exact word_upper70 w n

/-- Independent of project-specific notation. The elements of the finite
line set are subsets of the plane. Coincident zero sets count only once. -/
theorem halving_lines_30_exact :
    IsGreatest {p : ℕ | ∃ s : Finset (ℝ × ℝ), s.card = 30 ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
        (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) ≠ 0) ∧
      ∃ lines : Finset (Set (ℝ × ℝ)), lines.card = p ∧
        ∀ ℓ : Set (ℝ × ℝ), ℓ ∈ lines ↔
          ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
          ℓ = {x | A*x.1 + B*x.2 + C = 0} ∧
          (s.filter fun x => 0 < A*x.1 + B*x.2 + C).card = 14 ∧
          (s.filter fun x => A*x.1 + B*x.2 + C < 0).card = 14} 70 := by
  refine ⟨halving_lines_30_lower,?_⟩
  rintro _ ⟨s,n,gp,lines,rfl,mem⟩
  have eq : lines = halvingLines s := by
    ext ℓ
    exact (mem ℓ).trans (mem_affineLines n)
  rw [eq]
  exact lines_upper70 s n gp

end H30
