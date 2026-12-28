module

public import Sharp.Split

@[expose] public section

/-! Predecessor counts for the free-label argument. The rightward moves of x through
Z are exactly the labels of Z initially after x but now before x. A label originally
before x that has passed it cannot return, since a pair is exchanged at most once. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}


namespace Leg
variable (D : Leg s) {Z : Finset α}

/-- Number of rightward crossings by x through labels from Z up to time t. -/
def passed (Z : Finset α) (t : Nat) (x : α) :=
  D.prior (Z.filter fun y => D.start x y) t x

theorem prior_lift (h : ∀ y ∈ Z, D.R t y x → D.R j y x) :
    D.prior Z t x ≤ D.prior Z j x := by
  apply card_le_card
  intro y hy
  obtain ⟨m,q⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨m,h y m q⟩

theorem prior_raise (h : ∀ u ∈ Z, D.R t u x → D.R (t+1) u x)
    (e : D.step t x y) (hy : y ∈ Z) : D.prior Z t x < D.prior Z (t+1) x := by
  apply card_lt_card
  constructor
  · intro u hu
    obtain ⟨m,q⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨m,h u m q⟩
  · intro back
    exact D.asymm e.2.1 (mem_filter.mp (back (mem_filter.mpr ⟨hy,e.2.2⟩))).2

theorem passed_mono (Z : Finset α) (x : α) (tj : t ≤ j) (hi : j ≤ D.len) :
    D.passed Z t x ≤ D.passed Z j x := by
  refine D.prior_lift fun _ m p => ?_
  exact D.stays_reversed (Nat.zero_le _) tj hi (mem_filter.mp m).2 p

theorem passed_strict (e : D.step t x y) (hy : y ∈ Z) :
    D.passed Z t x < D.passed Z (t+1) x := by
  refine D.prior_raise ?_ e (mem_filter.mpr ⟨hy,D.before e (Nat.zero_le _)⟩)
  intro u m p
  exact D.stays_reversed (Nat.zero_le _) (Nat.le_succ _) e.1 (mem_filter.mp m).2 p

theorem passed_split (Z : Finset α) (x : α) (t : Nat) :
    D.passed Z t x + D.prior (Z.filter fun y => ¬D.start x y) t x = D.prior Z t x := by
  have h := card_filter_add_card_filter_not (s:=Z.filter fun y => D.R t y x)
    (fun y => D.start x y)
  unfold passed prior
  simp only [filter_filter] at h ⊢
  simpa only [and_comm] using h

theorem prior_passed (Z : Finset α) (x : α) (tj : t ≤ j) (hi : j ≤ D.len) :
    D.prior Z j x + D.passed Z t x ≤ D.prior Z t x + D.passed Z j x := by
  have weak : D.prior (Z.filter fun y => ¬D.start x y) j x ≤
      D.prior (Z.filter fun y => ¬D.start x y) t x := by
    apply D.prior_lift
    intro y hy p
    have u := (D.domain p).1
    have v := (D.domain p).2
    have ne := D.ne p
    have pre := (D.total 0 u v ne).resolve_right (mem_filter.mp hy).2
    exact (D.total t u v ne).resolve_right fun q =>
      D.asymm p (D.stays_reversed (Nat.zero_le _) tj hi pre q)
  have := D.passed_split Z x t
  have := D.passed_split Z x j
  omega

theorem passed_sum (Z : Finset α) (x : α) :
    D.passed Z D.len x = ∑ y ∈ Z, hit (D.start x y ∧ D.finish y x) := by
  simp only [passed,prior,sum_hit,filter_filter,finish]

end Leg
end
end H30
