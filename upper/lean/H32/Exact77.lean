module
public import H32.Ceiling77
public import H32.Lower77
public import Sharp.AllPrices
public import Sharp.W10_10_7
@[expose] public section

/-! The middle gate of every sweep is bounded first. Realizability
is used only in the direction from an actual point set to a sweep.
An explicit integer configuration attains the bound. -/
namespace H30

theorem Word.upper77 {α : Type} {s : Finset α} (w : Sweep s) (n : s.card=32) :
    w.count (fun g => g=16) ≤ 77 :=
  w.upper77_of_sharp (fun v k => word_upper70 v k) Cert.W10_10_7.bound n

end H30

namespace H32
open H30
open scoped Classical

theorem lines_upper77 (s : Finset Point) (n : s.card = 32) (gp : GeneralPosition s) :
    (lines s).card ≤ 77 := by
  obtain ⟨w,eq⟩ := real_to_word s n gp
  exact eq.trans_le (w.upper77 n)

theorem halving_lines_32_exact :
    IsGreatest {p : ℕ | ∃ s : Finset (ℝ × ℝ), s.card = 32 ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
        (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) ≠ 0) ∧
      ∃ ls : Finset (Set (ℝ × ℝ)), ls.card = p ∧
        ∀ ℓ : Set (ℝ × ℝ), ℓ ∈ ls ↔
          ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
          ℓ = {x | A*x.1 + B*x.2 + C = 0} ∧
          (s.filter fun x => 0 < A*x.1 + B*x.2 + C).card = 15 ∧
          (s.filter fun x => A*x.1 + B*x.2 + C < 0).card = 15} 77 := by
  refine ⟨halving_lines_32_lower77,?_⟩
  rintro _ ⟨s,n,gp,ls,rfl,mem⟩
  have eq : ls = lines s := by
    ext ℓ
    exact (mem ℓ).trans (mem_affineSet n)
  rw [eq]
  exact lines_upper77 s n gp

end H32
