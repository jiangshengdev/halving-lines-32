module

public import FiniteReversal

@[expose] public section

/-! The converse conversion preserves all gates at once. It removes silent
ticks and labels each path by the starting rank of its original label. -/
namespace H30.Literal
open Finset
variable {n t : Nat} {q : List Nat} {α : Type} {s : Finset α}

theorem before_append (x g : Nat) (ht : t ≤ q.length) :
    pos n (q ++ [g]) t x = pos n q t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have lt : t < q.length := ht
    have e : entry (q ++ [g]) t = entry q t := by
      unfold entry
      rw [List.getElem?_append_left lt]
    rw [pos,pos,ih lt.le,e]

theorem after_append (n x g : Nat) (q : List Nat) :
    pos n (q ++ [g]) (q ++ [g]).length x =
      swapAt n g (pos n q q.length x) := by
  have e : entry (q ++ [g]) q.length = g := by
    simp [entry]
  rw [List.length_append, List.length_singleton, pos,e,before_append x g le_rfl]

variable (w : Sweep s)

theorem rank_swap {x y z : α} (hz : z ∈ s) (e : w.step t x y) :
    swapAt s.card (w.rank t y) (w.rank t z) = w.rank (t+1) z := by
  obtain ⟨xmem,ymem⟩ := w.domain e.1
  obtain ⟨r,a,b⟩ := w.exchange e
  obtain ⟨lo,hi⟩ := w.gate_range e
  unfold swapAt
  rw [ite_eq_left (And.intro (show 0 < w.rank t y from lo) hi)]
  by_cases hx : z = x
  · subst z
    rw [ite_eq_left r.symm,a,r]
  by_cases hy : z = y
  · subst z
    rw [ite_eq_right (by omega : w.rank t y + 1 ≠ w.rank t y),ite_eq_left rfl,b]
    omega
  have nx : w.rank t z ≠ w.rank t x := fun h => hx (w.rank_inj t hz xmem h)
  have ny : w.rank t z ≠ w.rank t y := fun h => hy (w.rank_inj t hz ymem h)
  rw [ite_eq_right (show w.rank t z+1 ≠ w.rank t y by omega),ite_eq_right ny,w.unchanged e hx hy]

theorem rank_idle {x : α} (hx : x ∈ s) (h : ¬ ∃ a b, w.step t a b) :
    w.rank (t+1) x = w.rank t x := by
  rcases lt_trichotomy (w.rank t x) (w.rank (t+1) x) with rises|eq|drops
  · obtain ⟨y,swap⟩ := w.rising_step hx t rises
    exact (h ⟨x,y,swap⟩).elim
  · exact eq.symm
  · obtain ⟨y,swap⟩ := w.falling_step hx t drops
    exact (h ⟨y,x,swap⟩).elim

theorem prefix_list (t : Nat) :
    ∃ q : List Nat, q.length = span 0 t (w.event fun _ => True) ∧
      (∀ g, q.count g = span 0 t (w.event fun i => i = g)) ∧
      ∀ x ∈ s, pos s.card q q.length (w.rank 0 x) = w.rank t x := by
  induction t with
  | zero => exact ⟨[],by simp,by simp,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨q,len,count,ranks⟩ := ih
    by_cases active : ∃ x y, w.step t x y
    · obtain ⟨x,y,e⟩ := active
      refine ⟨q ++ [w.rank t y],?_,?_,?_⟩
      · rw [List.length_append,List.length_singleton,len,span.succ (Nat.zero_le t),
          w.event_of_step e,hit_yes trivial]
      · intro g
        rw [List.count_append,count,span.succ (Nat.zero_le t),w.event_of_step e]
        by_cases eq : w.rank t y = g
        · simp [eq,hit_yes]
        · simp [eq,hit_no]
      · intro z hz
        rw [after_append,ranks z hz,rank_swap w hz e]
    · have idle : ∀ P, w.event P t = 0 := fun _ => w.score_idle active _
      refine ⟨q,?_,?_,?_⟩
      · rw [len,span.succ (Nat.zero_le t),idle,Nat.add_zero]
      · intro g
        rw [count,span.succ (Nat.zero_le t),idle,Nat.add_zero]
      · intro z hz
        rw [ranks z hz,rank_idle w hz active]

theorem from_sweep (size : 2 ≤ s.card) :
    ∃ q : List Nat, Reversal s.card q ∧ ∀ g, q.count g = w.count (fun i => i=g) := by
  obtain ⟨q,len,cnt,run⟩ := prefix_list w w.L
  have count : 2*q.length = s.card*s.card - s.card := by
    rw [len]
    exact w.total_events
  have := Nat.mul_le_mul_right s.card size
  refine ⟨q,⟨by omega,count,?_⟩,cnt⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := w.has_rank 0 hx
  rw [run z hz]
  have m := w.rank_mirror hz 0
  rw [Nat.zero_add] at m
  omega

theorem from_sweep30 (size : s.card = 30) :
    ∃ q : List Nat, q.length = 435 ∧ (∀ x < 30, pos 30 q 435 x + x = 29) ∧
      ∀ g, q.count g = w.count (fun i => i=g) := by
  obtain ⟨q,V,cnt⟩ := from_sweep w (by omega)
  rw [size] at V
  have sz : q.length = 435 := by have := V.minimal; omega
  refine ⟨q,sz,?_,cnt⟩
  intro x hx
  have := V.finish x hx
  rw [sz] at this
  omega

/-- The two models attain exactly the same counts. -/
theorem same_counts :
    {p : Nat | ∃ q : List Nat, q.length = 435 ∧
      (∀ x < 30, pos 30 q 435 x + x = 29) ∧ q.count 15 = p} =
    {p : Nat | ∃ (β : Type) (a : Finset β) (u : Sweep a),
      a.card = 30 ∧ u.count (fun g => g=15) = p} := by
  ext p
  constructor
  · rintro ⟨q,size,rev,rfl⟩
    obtain ⟨u,eq⟩ := to_sweep30 q size rev
    exact ⟨Nat,range 30,u,card_range 30,eq 15⟩
  · rintro ⟨β,a,u,size,rfl⟩
    obtain ⟨q,len,rev,eq⟩ := from_sweep30 u size
    exact ⟨q,len,rev,eq 15⟩

end H30.Literal
