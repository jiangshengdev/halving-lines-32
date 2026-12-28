module
public import H32.Tags26
@[expose] public section

/-! Counts attached to the actual chronology, before the column sort.
A selected (run, index) pair determines its column on its own face. -/
namespace H30
noncomputable section
open Finset Chip
open scoped Classical
variable {α : Type} {s U : Finset α} {A B C : Leg s} {X Y Z : Plan26}
variable {t u g i j : Nat} {x y v w : α}

def board26 (k a b : Nat) (X Z : Plan26) : Board := ⟨k,a,b,X.s,X.r,Z.s,Z.r⟩

def locate26 (sd : Bool) (F : Plan26) (p : Nat × Nat) :=
  let d := 13+(F.s+p.1)%2-p.2
  (if sd then 31-d else d,p.1)

namespace Leg
variable (D : Leg s) (F : Plan26) (sd : Bool) (Q : Board)

theorem tag26_start (st : (if sd then Q.t else Q.s)=F.s) :
    Q.beginAt (D.tag26 U sd F t y).c = F.s := by
  have side := D.tag26_side (U:=U) (t:=t) (y:=y) F sd
  unfold Board.beginAt
  rw [←st]
  conv_rhs => rw [←side]
  simp [second]

theorem tag26_score (st : (if sd then Q.t else Q.s)=F.s)
    (sub : U ⊆ s) (disj : Disjoint (D.home 11) U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    Token.selected Q (D.tag26 U sd F t y) = true ↔ D.rank t y=F.height t := by
  have eq : Q.gate (D.tag26 U sd F t y).c (D.tag26 U sd F t y).j=F.height t := by
    unfold Board.gate
    rw [D.tag26_start F sd Q st]
    rfl
  rw [Token.selected,decide_eq_true_iff,eq]
  have h := F.range t
  exact D.tag26_agree F sd sub disj e hx hy h.1 h.2

theorem tag26_slot (sub : U ⊆ s) (disj : Disjoint (D.home 11) U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) (g : D.rank t y=F.height t) :
    (D.tag26 U sd F t y).loc = locate26 sd F (D.place26 F U t) := by
  have r := F.range t
  have z := (D.depth_agree (r:=11) sub disj e hx hy (g:=F.height t) (by omega) (by omega)).mp g
  have q := D.prior_eq sub (sub hy) t
  rw [g] at q
  have eq : F.height t - D.front U (F.height t) t = D.depth 11 U t y := by omega
  unfold Token.loc locate26 tag26 place26
  dsimp only
  unfold Plan26.height at eq ⊢
  rw [eq]

theorem tag26_count (st : (if sd then Q.t else Q.s)=F.s)
    (sub : U ⊆ s) (disj : Disjoint (D.home 11) U) :
    let xs := D.copyAt U (D.tag26 U sd F) D.len
    Chip.tally Q xs = D.inner26 U F ∧
      cells Q xs = (D.spots26 F U D.len).image (locate26 sd F) := by
  refine along (Nat.zero_le D.len) (fun t =>
    Chip.tally Q (D.copyAt U (D.tag26 U sd F) t) = span 0 t (D.own26 U F) ∧
    cells Q (D.copyAt U (D.tag26 U sd F) t) =
      (D.spots26 F U t).image (locate26 sd F)) ?_ ?_
  · simp [Chip.tally,copyAt,cells,spots26,times26]
  intro t _ _ h
  rw [span.succ (Nat.zero_le t),← h.1,D.spots26_succ]
  by_cases picked : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U
  · obtain ⟨x,y,e,hx,hy⟩ := picked
    rw [D.copy_step _ e hx hy,D.active26_step F e,own26,D.atom_step e]
    have test := D.tag26_score F sd Q st sub disj e hx hy
    by_cases g : D.rank t y=F.height t
    · have yes := test.mpr g
      have id := D.tag26_slot F sd sub disj e hx hy g
      have cc := h.2
      unfold cells at cc
      simp [Chip.tally,List.countP_append,cells,List.filter_append,yes,hx,hy,g,id,cc,hit]
    · have no := mt test.mp g
      have cc := h.2
      unfold cells at cc
      simp [Chip.tally,List.countP_append,cells,List.filter_append,no,hx,hy,g,cc,hit]
  · have off : ¬D.active26 F U t := fun ⟨x,y,e,hx,hy,_⟩ => picked ⟨x,y,e,hx,hy⟩
    have zero : D.own26 U F t = 0 := hit_no off
    rw [D.copy_idle _ picked,zero,Nat.add_zero,ite_eq_right off,h.2]
    exact ⟨rfl,rfl⟩

theorem silent26_inactive (U : Finset α) (t : Nat) (y : α) :
    ¬live (D.silent26 U t y) := by
  intro h
  have z := (of_decide_eq_true h).2
  simp only [silent26,Chip.depth,show ¬15<15 by decide,ite_false] at z
  omega

theorem silent26_count (U : Finset α) (Q : Board) :
    let xs := D.copyAt U (D.silent26 U) D.len
    Chip.tally Q xs=0 ∧ cells Q xs=∅ := by
  refine along (Nat.zero_le D.len) (fun t =>
    Chip.tally Q (D.copyAt U (D.silent26 U) t)=0 ∧
      cells Q (D.copyAt U (D.silent26 U) t)=∅) ?_ ?_
  · simp [Chip.tally,copyAt,cells]
  intro t _ _ ih
  by_cases picked : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U
  · obtain ⟨x,y,e,hx,hy⟩ := picked
    have no : ¬Token.selected Q (D.silent26 U t y) :=
      fun h => D.silent26_inactive U t y (Token.relevant h)
    rw [D.copy_step _ e hx hy]
    simp [Chip.tally,cells,no,List.countP_append] at ih ⊢
    exact ih
  · rw [D.copy_idle _ picked];exact ih
end Leg
end
end H30
