module
public import H32.FrameBudget
@[expose] public section

/-! A second application of the three-pole deletion, now to 29 labels.
The deep total and resident identities adapt Sharp.Entry, Sharp.Residents
and Sharp.Split to 26 labels and four active heights. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

namespace Word
variable (w : Sweep s)
variable (W : Window w.L)
private theorem five_gates26 {g : Nat} (pos : 1 ≤ g) (hi : g < 26) :
    hit (Shallow 26 9 g) + hit (g=11) + hit (g=12) + hit (g=13) + hit (g=14) + hit (g=15) =
      hit True := by
  unfold hit Shallow Budget.layer
  split <;> split <;> split <;> split <;> split <;> split <;> simp_all only [ite_true] <;> omega

theorem deep_tick26 (n : s.card = 26) (t : Nat) :
    w.event (Shallow s.card 9) t + w.gate 11 t + w.gate 12 t + w.gate 13 t + w.gate 14 t + w.gate 15 t =
      w.event (fun _ => True) t := by
  by_cases h : ∃ x y, w.step t x y
  · obtain ⟨x,y,e⟩ := h
    have g := w.gate_range e
    rw [n] at g ⊢
    simp only [w.gate_of_step e,w.event_of_step e]
    exact five_gates26 g.1 g.2
  · unfold gate event
    simp only [w.score_idle h,Nat.add_zero]

theorem deep_total26 (n : s.card = 26) :
    w.shallow 9 + w.gates W 11 + w.gates W 12 + w.gates W 13 + w.gates W 14 + w.gates W 15 = 325 := by
  have total := w.total_events
  rw [n] at total
  have h := W.sum_ext (f:=fun t => w.event (Shallow s.card 9) t + w.gate 11 t +
      w.gate 12 t + w.gate 13 t + w.gate 14 t + w.gate 15 t) (g:=w.event (fun _ => True))
      (fun t _ => w.deep_tick26 n t)
  rw [W.sum_add,W.sum_add,W.sum_add,W.sum_add,W.sum_add,w.sum_shallow,
    w.sum_event W (fun _ _ _ => Iff.rfl)] at h
  unfold gates
  omega



end Word

structure Layer26 (r : Nat) (A B C : Leg s) : Prop extends Chain A B C where
  size : s.card = 2*r+4

def fourVol (A B C : Leg s) (r : Nat) :=
  total3 A B C (r+1) + total3 A B C (r+2) +
  total3 A B C (r+3) + total3 A B C (r+4)

theorem Trim.budget26 {w : Sweep s} (T : Trim w) (n : s.card = 29) :
    let D := T.inner.leg₀ T.W
    let E := T.inner.leg₁ T.W
    let F := T.inner.leg₂ T.W
    Layer26 11 D E F ∧ 239 + total3 D E F 11 ≤ w.shallow 11 ∧
    394 ≤ w.shallow 11 + fourVol D E F 11 := by
  have small : T.core.card = 26 := by rw [T.size,n]
  have cut := T.recurrence (k:=11) (by omega) (by decide)
  have eq : under T.core.card 11 = Shallow T.core.card 9 := by
    funext i
    exact propext ⟨And.right, fun a => ⟨by decide,a⟩⟩
  rw [eq] at cut
  change 69 + T.inner.shallow 9 + T.inner.gates T.W 11 ≤ w.shallow 11 at cut
  have := T.inner.s9 small
  have := T.inner.deep_total26 T.W small
  dsimp only
  refine ⟨⟨T.inner.chain T.W,small⟩,?_⟩
  simp only [fourVol,total3,Nat.reduceAdd]
  have := T.inner.all_gates T.W 11
  have := T.inner.all_gates T.W 12
  have := T.inner.all_gates T.W 13
  have := T.inner.all_gates T.W 14
  have := T.inner.all_gates T.W 15
  omega

namespace Layer26
variable (P : Layer26 r A B C)
include P

theorem rot : Layer26 r B C A := ⟨P.toChain.rot,P.size⟩
theorem dual : Layer26 r A.rev C.rev B.rev := ⟨P.toChain.dual,P.size⟩

theorem last (hx : x ∈ B.home r) : r+4 ≤ A.rank A.len x := by
  have := P.ab.ranks (B.home_sub _ hx)
  have := B.stays hx (Nat.zero_le _)
  have := P.size
  omega

theorem first (hx : x ∈ C.home r) : r+4 ≤ A.rank 0 x := by
  have := P.ca.ranks (C.home_sub _ hx)
  have := C.stays hx le_rfl
  have := P.size
  omega

theorem disj : Disjoint (A.home r) (B.home r) := by
  apply disjoint_left.mpr
  intro x hx hy
  have := P.last hy
  have := A.stays hx le_rfl
  omega

theorem cap : (A.home r).card ≤ r := by
  rw [← A.home_low (Nat.zero_le _) le_rfl]
  exact le_trans (card_le_card (filter_subset_filter _ (A.home_sub r)))
    (A.full 0 (by have := P.size;omega)).le

theorem right : Outward A (B.home r) := by
  intro t x y e hy
  by_contra xout
  obtain ⟨u,l,high⟩ := B.leaves (A.domain e.2.1).1 xout
  have n := (P.toChain.one (x:=x) (y:=y) ⟨t,.inl e⟩).1
  have pre := (P.ab y x).mp (A.after e e.1 le_rfl)
  have cmp := B.rank_lt ((B.no_meet n l).mpr pre)
  have := B.stays hy l
  omega

theorem left : Outward A.rev (C.home r) := P.dual.right

theorem from_left (e : A.step t x y) (hx : x ∈ C.home r) : y ∈ C.home r :=
  P.left (A.back_step e) hx

theorem population : (A.home r).card + (B.home r).card + (C.home r).card +
    (spare r A B C).card = 2*r+4 := by
  have h := card_sdiff_add_card_eq_card
    (union_subset (union_subset (A.home_sub r) (B.home_sub r)) (C.home_sub r))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨P.rot.rot.disj.symm,P.rot.disj⟩),
    card_union_of_disjoint P.disj,P.size] at h
  exact (Nat.add_comm _ _).trans h

theorem balance (lo : r ≤ k) (hi : k ≤ r+4) (ht : t ≤ A.len) :
    (A.home r).card + A.front (B.home r) k t + A.front (C.home r) k t +
      A.front (spare r A B C) k t = k := by
  have sub := union_subset (union_subset (A.home_sub r) (B.home_sub r)) (C.home_sub r)
  have h := A.front_union (disjoint_sdiff_self_right : Disjoint
    (A.home r ∪ B.home r ∪ C.home r) (spare r A B C)) k t
  rw [union_sdiff_of_subset sub,
    A.full t (by have := P.size;omega),
    A.front_union (disjoint_union_left.mpr ⟨P.rot.rot.disj.symm,P.rot.disj⟩),
    A.front_union P.disj,A.home_low ht lo] at h
  exact h.symm

theorem drop (lo : r ≤ k) (hi : k ≤ r+4) :
    A.exits (B.home r) k + A.front (spare r A B C) k 0 + (A.home r).card = k := by
  have h := P.balance lo hi (Nat.zero_le _)
  have e := Outward.drop P.right k
  rw [A.all_high (fun _ m => hi.trans (P.first m))] at h
  rw [A.all_high (fun _ m => hi.trans (P.last m))] at e
  omega


theorem split_gate (lo : r ≤ k) :
    A.gate k = A.exits (B.home r) k + A.inside (B.home r) k + A.inside (C.home r) k +
      ∑ z ∈ spare r A B C, A.push z k := by
  unfold Leg.push
  rw [A.sum_by_push (spare r A B C) (fun _ _ g => g=k)]
  unfold Leg.gate Leg.count Leg.exits Leg.inside Leg.internal Leg.mass
  rw [← span.add (Nat.zero_le _),← span.add (Nat.zero_le _),← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  unfold Leg.depart
  by_cases h : ∃ x y, A.step t x y
  · obtain ⟨x,y,e⟩ := h
    simp only [A.atom_step e]
    by_cases g : A.rank t y = k
    · have a := (A.home_away e (lo.trans g.ge)).1
      have dom := (A.domain e.2.1).1
      by_cases b : x ∈ B.home r
      · have c := disjoint_left.mp P.rot.disj b
        by_cases d : y ∈ B.home r <;> simp [g,mem_spare,a,b,c,d,hit]
      · by_cases c : x ∈ C.home r
        · have d := P.from_left e c
          simp [g,mem_spare,a,b,c,d,hit]
        · simp [g,mem_spare,a,b,c,dom,hit]
    · simp [g,hit]
  · simp only [A.atom_idle h,Nat.add_zero]

theorem low_charge :
    r + A.inside (B.home r) r + A.inside (C.home r) r ≤
      A.gate r + (A.home r).card := by
  have eq := P.drop (k:=r) le_rfl (by omega)
  have h : A.front (spare r A B C) r 0 ≤ ∑ z ∈ spare r A B C, A.push z r := by
    rw [A.front_sum]
    exact Rows.sum_mono fun _ m =>
      A.push_low (mem_spare.mp m).1 (mem_spare.mp m).2.1
  rw [P.split_gate le_rfl];omega


theorem budget : r + (spare r A B C).card + used r A B C ≤ total3 A B C r + 4 := by
  have := P.population
  have := P.low_charge
  have := P.rot.low_charge
  have := P.rot.rot.low_charge
  unfold total3 used innerLow
  omega

theorem empty26 (low : total3 A B C r + 4 ≤ r) :
    (spare r A B C).card = 0 ∧ used r A B C = 0 := by
  have := P.budget
  omega

end Layer26
end
end H30
