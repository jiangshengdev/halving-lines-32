module
public import H30.Deletion
@[expose] public section

/-!
Keep one of the three extreme labels and delete the other two.
A tick involving the retained pole cannot be an inner tick.
All rank comparisons with the pole are in the state *after* the tick.
-/
namespace H32.Retain
open H30 Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {w : Sweep s}

structure Pole (T : Trim w) where
  z : α
  mem : z ∈ s
  out : z ∉ T.core
  extreme : ∃ t, w.rank t z = 0

namespace Pole
variable {T : Trim w} (P : Pole T) {t : Nat} {x y : α}

def keep : Finset α := insert P.z T.core

theorem keep_sub : P.keep ⊆ s := by
  intro a ha
  rcases mem_insert.mp ha with h|h
  · exact h.symm ▸ P.mem
  · exact T.sub h

def v : Sweep P.keep := w.restrict (fun a => a ∈ P.keep) (fun h => P.keep_sub h)

theorem inside (h : x ∈ T.core) : x ∈ P.keep := mem_insert_of_mem h

theorem size (n : s.card = 32) : P.keep.card = 30 := by
  rw [keep,card_insert_of_notMem P.out,T.size,n]

theorem first : ∃ t, P.v.rank t P.z = 0 := by
  obtain ⟨t,h⟩ := P.extreme
  refine ⟨t,Nat.eq_zero_of_le_zero ?_⟩
  rw [← h]
  apply card_le_card
  intro y hy
  exact w.mem_below.mpr (P.v.mem_below.mp hy).2.2

theorem keepStep (e : T.inner.step t x y) : P.v.step t x y := by
  obtain ⟨hx,hy,d⟩ := T.step.mp e
  exact ⟨⟨P.inside hx,P.inside hy,d.1⟩,P.inside hy,P.inside hx,d.2⟩

theorem keepRank (hy : y ∈ T.core) (t : Nat) :
    P.v.rank t y = T.inner.rank t y + hit (w.R t P.z y) := by
  by_cases a : w.R t P.z y
  · have h : P.v.below t y = insert P.z (T.inner.below t y) := by
      ext b
      rw [P.v.mem_below,mem_insert,T.inner.mem_below]
      constructor
      · intro r
        rcases mem_insert.mp r.1 with h|h
        · exact .inl h
        · exact .inr ⟨h,hy,r.2.2⟩
      · rintro (rfl|r)
        · exact ⟨mem_insert_self _ _,P.inside hy,a⟩
        · exact ⟨P.inside r.1,P.inside hy,r.2.2⟩
    have no : P.z ∉ T.inner.below t y := fun b => P.out (T.inner.mem_below.mp b).1
    rw [Word.rank,h,card_insert_of_notMem no,hit_yes a]
    rfl
  · have h : P.v.below t y = T.inner.below t y := by
      ext b
      rw [P.v.mem_below,T.inner.mem_below]
      constructor
      · intro r
        rcases mem_insert.mp r.1 with rfl|h
        · exact (a r.2.2).elim
        · exact ⟨h,hy,r.2.2⟩
      · intro r
        exact ⟨P.inside r.1,P.inside hy,r.2.2⟩
    rw [Word.rank,h,hit_no a,Nat.add_zero]
    rfl

theorem transport (n : s.card = 32) (cov : T.W.covers t)
    (e : T.inner.step t x y) (g : Nat)
    (side : (g = 14 ∧ w.rank (t+1) P.z ≤ 14) ∨ (g = 15 ∧ 16 ≤ w.rank (t+1) P.z))
    (hg : T.inner.rank t y = g) : P.v.rank t y = 15 := by
  obtain ⟨hx,hy,d⟩ := T.step.mp e
  have nx : P.z ≠ x := fun eq => P.out (eq.symm ▸ hx)
  have ny : P.z ≠ y := fun eq => P.out (eq.symm ▸ hy)
  have ex := w.exchange d
  have iz := w.unchanged d nx ny
  rw [P.keepRank hy,hg]
  rcases side with ⟨rfl,h⟩|⟨rfl,h⟩
  · have hi := T.rank_eq hy t
    have ne : w.rank t P.z ≠ w.rank t y :=
      fun eq => ny (w.rank_inj t P.mem (T.sub hy) eq)
    have lt : w.rank t P.z < w.rank t y := by omega
    rw [hit_yes ((w.rank_compare P.mem (T.sub hy)).mp lt)]
  · have lift := T.lift cov e
    rw [n] at lift
    have bg : w.rank t y = 16 := (lift.even_middle (by decide : 3 ≤ 16)).mpr hg
    rw [hit_no (fun r : w.R t P.z y => by have := w.rank_lt r; omega)]

def free (t : Nat) := P.v.gate 15 t - P.v.atPole P.z (fun g => g = 15) t

theorem bound (n : s.card = 32) (cov : T.W.covers t) (g : Nat)
    (side : (g = 14 ∧ w.rank (t+1) P.z ≤ 14) ∨ (g = 15 ∧ 16 ≤ w.rank (t+1) P.z)) :
    T.inner.gate g t ≤ P.free t := by
  by_cases h : ∃ x y, T.inner.step t x y
  · obtain ⟨x,y,e⟩ := h
    rw [Word.gate,T.inner.event_of_step e]
    by_cases hg : T.inner.rank t y = g
    · have hxy := P.transport n cov e g side hg
      obtain ⟨hx,hy,_⟩ := T.step.mp e
      have no : ¬ ((P.z = x ∨ P.z = y) ∧ P.v.rank t y = 15) := by
        rintro ⟨h,_⟩
        rcases h with h|h
        · exact P.out (h.symm ▸ hx)
        · exact P.out (h.symm ▸ hy)
      rw [hit_yes hg,free,Word.gate,P.v.event_of_step (P.keepStep e),
        Word.atPole,P.v.score_of_step (P.keepStep e),hit_yes hxy,hit_no no]
    · rw [hit_no hg]
      exact Nat.zero_le _
  · unfold Word.gate Word.event
    rw [T.inner.score_idle h]
    exact Nat.zero_le _

theorem freeTotal (n : s.card = 32) :
    T.W.sum P.free + 1 = P.v.count (fun g => g=15) := by
  have n30 : P.keep.card = 2*15 := P.size n
  have h : T.W.sum P.free +
      T.W.sum (P.v.atPole P.z (fun g => g=15)) = T.W.sum (P.v.gate 15) := by
    rw [← T.W.sum_add]
    apply T.W.sum_ext
    intro u _
    apply Nat.sub_add_cancel
    unfold Word.atPole Word.gate Word.event Word.score
    by_cases a : ∃ x y, P.v.step u x y ∧ (P.z = x ∨ P.z = y) ∧ P.v.rank u y = 15
    · obtain ⟨x,y,d,_,hg⟩ := a
      rw [hit_yes (show ∃ x y, P.v.step u x y ∧ P.v.rank u y = 15 from ⟨x,y,d,hg⟩)]
      unfold hit
      split <;> omega
    · rw [hit_no a]
      exact Nat.zero_le _
  have central : T.W.sum (P.v.atPole P.z (fun g => g=15)) = 1 :=
    P.v.sum_central_pole T.W (mem_insert_self _ _) P.first n30 (by decide)
  rw [central] at h
  exact h.trans (P.v.sum_event T.W (show SymGate P.keep.card (fun g => g=15)
    from n30.symm ▸ sym_middle 15))

end Pole
end
end H32.Retain
