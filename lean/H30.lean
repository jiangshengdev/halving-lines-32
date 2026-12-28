module

public import H30.Profiles
public import H30.Ordinal
public import H30.Terminal
public import H30.Affine

@[expose] public section

/-! A universal upper bound only. There is no assumption on realizability,
hull size, crossing number, or any input enumeration of combinatorial types. -/
namespace H30
open scoped Classical

theorem no_full {α : Type} {s : Finset α} {A B C : Leg s}
    (P : Full A B C) : False := by
  obtain ⟨a,b,c⟩ := P.final_lengths
  obtain ⟨l,L⟩ := P.toPacked.representation
  obtain ⟨r,R⟩ := P.rot.toPacked.representation
  obtain ⟨t,T⟩ := P.rot.rot.toPacked.representation
  have p := L.path
  have q := R.path
  have s' := T.path
  have pq := P.avoid L R
  have qs := P.rot.avoid R T
  have sp := P.rot.rot.avoid T L
  simp only [a,b,c] at p q s' pq qs sp
  apply Finite.excluded p q s' pq qs sp
  rw [L.center,R.center,T.center]
  have := P.middle_total
  omega

theorem no_critical {α : Type} {s : Finset α} {w : Sweep s} {W : Window w.L}
    (h : Critical w W) : False := by
  have P := w.pack W h
  exact no_full (show Full (w.leg₀ W) (w.leg₁ W) (w.leg₂ W) from ⟨P,P.population⟩)

theorem inner_upper {α : Type} {s : Finset α} (w : Sweep s) (W : Window w.L)
    (n : s.card = 27) : w.gates W 14 ≤ 68 := by
  by_contra! h
  exact no_critical (critical_inner (w:=w) (W:=W) n h).1

theorem word_upper {α : Type} {s : Finset α} (w : Sweep s) (n : s.card = 30) :
    w.count (fun g => g=15) ≤ 71 := by
  by_contra! h
  obtain ⟨_,T,C,_⟩ := critical_of_large w n h
  exact no_critical C

theorem real_upper (s : Finset Point) (n : s.card = 30) (gp : GeneralPosition s) :
    halvingCount s ≤ 71 := by
  obtain ⟨w,eq⟩ := real_to_word s n gp
  exact eq.trans_le (word_upper w n)

theorem lines_upper (s : Finset Point) (n : s.card = 30) (gp : GeneralPosition s) :
    (halvingLines s).card ≤ 71 := by
  rw [line_count s gp]
  exact real_upper s n gp

/-- Each distinct real affine line is counted once, as a subset of the plane. -/
theorem halving_lines_30 :
    ∀ s : Finset (ℝ × ℝ), s.card = 30 →
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
        (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) ≠ 0) →
      ∃ lines : Finset (Set (ℝ × ℝ)), lines.card ≤ 71 ∧
        ∀ ℓ : Set (ℝ × ℝ), ℓ ∈ lines ↔
          ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
          ℓ = {p | A*p.1 + B*p.2 + C = 0} ∧
          (s.filter fun p => 0 < A*p.1 + B*p.2 + C).card = 14 ∧
          (s.filter fun p => A*p.1 + B*p.2 + C < 0).card = 14 := by
  intro s n gp
  exact ⟨halvingLines s,lines_upper s n gp,fun _ => (mem_affineLines n).symm⟩

end H30
