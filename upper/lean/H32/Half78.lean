module
public import H30.Chain
@[expose] public section

/-! Extend a finite half-period of orders to a sweep. The recursive
extension follows H30.Schedule. The finite hypothesis below is uniqueness
of the unordered crossing time, with no formula for those times needed. -/
namespace H30
noncomputable section
variable {α : Type}

structure Half78 (S : Finset α) where
  L : Nat
  length : 0<L
  F : Nat → α → α → Prop
  F_domain : ∀ {t x y}, F t x y → x ∈ S ∧ y ∈ S
  F_asymm : ∀ {t x y}, F t x y → ¬F t y x
  F_trans : ∀ {t x y z}, F t x y → F t y z → F t x z
  F_total : ∀ (t : Nat) {x y}, x ∈ S → y ∈ S → x ≠ y → F t x y ∨ F t y x
  finish : ∀ x y, F L x y ↔ F 0 y x
  single : ∀ {t x y z p}, t<L → Switch F t x y → Switch F t z p → x=z ∧ y=p
  once : ∀ {t u x y}, t<L → u<L → Switch F t x y → (Switch F u x y ∨ Switch F u y x) → t=u

namespace Half78
variable {S : Finset α} (s : Half78 S) {t : Nat} {x y z v : α}

def R (t : Nat) (x y : α) : Prop :=
  if t < s.L then s.F t x y else R (t-s.L) y x
termination_by t
decreasing_by have := s.length; omega

theorem opposite (t : Nat) (x y : α) : s.R (t+s.L) x y ↔ s.R t y x := by
  rw [R, ite_eq_right (show ¬t+s.L < s.L by omega), Nat.add_sub_cancel]

theorem first_half (ht : t ≤ s.L) (x y : α) : s.R t x y ↔ s.F t x y := by
  by_cases h : t < s.L
  · rw [R, ite_eq_left h]
  have endpt : t = s.L := by omega
  rw [endpt, R, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, R, ite_eq_left s.length]
  exact (s.finish x y).symm

theorem R_domain (h : s.R t x y) : x ∈ S ∧ y ∈ S := by
  induction t using Nat.strongRecOn generalizing x y with
  | ind t ih =>
    rw [R] at h
    split at h
    · exact s.F_domain h
    · have := s.length
      exact (ih (t-s.L) (by omega) h).symm

theorem R_asymm (h : s.R t x y) : ¬s.R t y x := by
  induction t using Nat.strongRecOn generalizing x y with
  | ind t ih =>
    rw [R] at h ⊢
    split at h <;> rename_i e
    · rw [ite_eq_left e]; exact s.F_asymm h
    · rw [ite_eq_right e]; have := s.length; exact ih (t-s.L) (by omega) h

theorem R_total (t : Nat) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    s.R t x y ∨ s.R t y x := by
  induction t using Nat.strongRecOn generalizing x y with
  | ind t ih =>
    by_cases e : t < s.L
    · rw [s.first_half (Nat.le_of_lt e), s.first_half (Nat.le_of_lt e)]
      exact s.F_total t hx hy hne
    · obtain ⟨u, e'⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
      rw [e', Nat.add_comm s.L u, s.opposite, s.opposite]
      have := s.length
      exact ih u (by omega) hy hx (Ne.symm hne)

theorem R_trans (h : s.R t x y) (k : s.R t y z) : s.R t x z := by
  induction t using Nat.strongRecOn generalizing x y z with
  | ind t ih =>
    rw [R] at h k ⊢
    by_cases e : t < s.L
    · simp only [ite_eq_left e] at h k ⊢
      exact s.F_trans h k
    · simp only [ite_eq_right e] at h k ⊢
      have := s.length
      exact ih (t-s.L) (by omega) k h

theorem switch_first (ht : t<s.L) : Switch s.R t x y ↔ Switch s.F t x y := by
  unfold Switch
  rw [s.first_half ht.le, s.first_half (Nat.succ_le_of_lt ht)]

theorem switch_opposite (t : Nat) (x y : α) :
    Switch s.R (t+s.L) x y ↔ Switch s.R t y x := by
  unfold Switch
  rw [show t+s.L+1=t+1+s.L by omega, s.opposite, s.opposite]

theorem unique (h : Switch s.R t x y) (k : Switch s.R t z v) :
    x = z ∧ y = v := by
  induction t using Nat.strongRecOn generalizing x y z v with
  | ind t ih =>
    by_cases e : t < s.L
    · rw [s.switch_first e] at h k
      exact s.single e h k
    · have := s.length
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
      rw [Nat.add_comm s.L u, s.switch_opposite] at h k
      exact (ih u (by omega) h k).symm

theorem reduce {u : Nat} (lt : t < u) (small : u < t+s.L)
    (h : Switch s.R t x y) (k : Switch s.R u y x) : False := by
  induction t using Nat.strongRecOn generalizing u x y with
  | ind t ih =>
    by_cases e : t < s.L
    · rw [s.switch_first e] at h
      by_cases f : u < s.L
      · rw [s.switch_first f] at k
        exact lt.ne (s.once e f h (.inr k))
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt f)
        rw [Nat.add_comm s.L j, s.switch_opposite, s.switch_first (show j < s.L by omega)] at k
        have := s.once e (show j<s.L by omega) h (.inl k)
        omega
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show s.L ≤ u by omega)
      rw [hi, Nat.add_comm s.L i, s.switch_opposite] at h
      rw [hj, Nat.add_comm s.L j, s.switch_opposite] at k
      have := s.length
      exact ih i (by omega) (u := j) (by omega) (by omega) h k

def word : Sweep S where
  L := s.L
  length := s.length
  R := s.R
  domain := s.R_domain
  asymm := s.R_asymm
  trans := s.R_trans
  total t _ _ hx hy ne := s.R_total t hx hy ne
  antipode := s.opposite
  single := s.unique
  reduced h k g := s.reduce h k g

end Half78
end
end H30
