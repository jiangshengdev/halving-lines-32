module
public import H32.Weight78
@[expose] public section

/-! The row estimate and the central-cell estimate can be combined separately
for each of the three groups, even with multiple free labels. Disabling a
group in the guard treats its internal swaps as mixed. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

def costs78 (A B C : Leg s) : Nat :=
  A.charge (B.home 13) (spare 13 A B C) (16-(A.home 13).card) +
  C.rev.charge (B.home 13) (spare 13 A B C) (16-(C.home 13).card)

def score78 (A B C : Leg s) : Nat :=
  2*(A.inside (B.home 13) 15 + C.inside (B.home 13) 15) -
    ((A.seen78 (B.home 13) A.len).card + (C.seen78 (B.home 13) C.len).card)

def win78 (A B C : Leg s) := min (earned 13 A B C) (score78 A B C + costs78 A B C)

def chosen78 (A B C : Leg s) : Finset α :=
  if score78 A B C + costs78 A B C ≤ earned 13 A B C then B.home 13 else ∅

theorem chosen78_sub (A B C : Leg s) : chosen78 A B C ⊆ B.home 13 := by
  unfold chosen78
  split
  · exact Subset.rfl
  · exact empty_subset _

theorem chosen78_out {D : Leg s} (o : Outward D (B.home 13)) :
    Outward D (chosen78 A B C) := by
  unfold chosen78
  split
  · exact o
  · intro _ _ _ _ no
    exact (notMem_empty _ no).elim

theorem chosen78_pay (A B C : Leg s) :
    earned 13 A B C + 2*(A.inside (chosen78 A B C) 15 + C.inside (chosen78 A B C) 15) ≤
    win78 A B C + A.area (chosen78 A B C) 13 + C.area (chosen78 A B C) 13 +
      (A.seen78 (chosen78 A B C) A.len).card + (C.seen78 (chosen78 A B C) C.len).card := by
  unfold win78 chosen78
  split
  · unfold earned score78 costs78 at *
    simp only [Nat.reduceAdd] at *
    omega
  · have empty (D : Leg s) : D.inside ∅ 15 = 0 := by
      unfold Leg.inside Leg.internal Leg.mass
      apply span.zero (Nat.zero_le _)
      intro t _ _
      exact hit_no fun ⟨_,_,_,m,_⟩ => notMem_empty _ m
    rw [empty,empty]
    omega

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem selective :
    2*A.gate 15 + A.area (chosen78 A B C) 13 + A.area (chosen78 B C A) 13 +
      A.books78 (chosen78 A B C) (chosen78 B C A) A.len ≤
    A.volume 13 + 1 + 2*(A.inside (chosen78 A B C) 15 + A.inside (chosen78 B C A) 15) := by
  exact A.weight78 (P.rot.disj.mono (chosen78_sub _ _ _) (chosen78_sub _ _ _))
    (chosen78_out P.right) (chosen78_out P.left)

theorem mixed_volume :
    A.volume 13 + B.volume 13 + C.volume 13 + (spare 13 A B C).card*(19+(spare 13 A B C).card) ≤
      earned 13 A B C + earned 13 B C A + earned 13 C A B +
      3*(16+(spare 13 A B C).card) + 4*Lengths.pairs (spare 13 A B C).card := by
  have sub : spare 13 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have := P.toChain.zz_total sub
  have := P.cap
  have := P.rot.cap
  have := P.rot.rot.cap
  have := P.population
  have dims : 19+(spare 13 A B C).card =
      (16-(A.home 13).card) + (16-(B.home 13).card) + (16-(C.home 13).card) := by omega
  have a := P.mixed_arc
  have b := P.rot.mixed_arc
  have c := P.rot.rot.mixed_arc
  rw [dims,Nat.mul_add,Nat.mul_add]
  unfold earned
  rw [spare_rot 13 B C A,spare_rot 13 A B C] at c ⊢
  rw [spare_rot 13 A B C] at b
  simp only [Nat.reduceAdd] at a b c ⊢
  omega

theorem required78 :
    147 + (spare 13 A B C).card*(19+(spare 13 A B C).card) ≤
      win78 A B C + win78 B C A + win78 C A B +
      3*(16+(spare 13 A B C).card) + 4*Lengths.pairs (spare 13 A B C).card := by
  have m := P.middle
  simp only [total3,Nat.reduceAdd] at m
  have := P.mixed_volume
  have a := P.selective
  have b := P.rot.selective
  have c := P.rot.rot.selective
  unfold Leg.books78 at a b c
  have := chosen78_pay A B C
  have := chosen78_pay B C A
  have := chosen78_pay C A B
  omega

theorem target78 :
    147 ≤ win78 A B C + win78 B C A + win78 C A B +
      (match (spare 13 A B C).card with
       | 0 => 48 | 1 => 31 | 2 => 16 | _ => 3) := by
  have f := P.few
  have h := P.required78
  have test : (spare 13 A B C).card = 0 ∨ (spare 13 A B C).card = 1 ∨
      (spare 13 A B C).card = 2 ∨ (spare 13 A B C).card = 3 := by omega
  rcases test with e|e|e|e <;> rw [e] at h ⊢ <;>
    simp only [Lengths.pairs,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv] at h ⊢ <;> omega


/- Sorting by the six symmetries, as in H32.Cases. -/
theorem sorted78 :
    ∃ D E F : Leg s, Frame78 13 D E F ∧
      (D.home 13).card ≤ (E.home 13).card ∧ (E.home 13).card ≤ (F.home 13).card := by
  rcases le_total (A.home 13).card (B.home 13).card with ab|ba
  · rcases le_total (B.home 13).card (C.home 13).card with bc|cb
    · exact ⟨_,_,_,P,ab,bc⟩
    rcases le_total (A.home 13).card (C.home 13).card with ac|ca
    · exact ⟨_,_,_,P.dual,ac,cb⟩
    · exact ⟨_,_,_,P.rot.rot,ca,ab⟩
  · rcases le_total (A.home 13).card (C.home 13).card with ac|ca
    · exact ⟨_,_,_,P.rot.dual,ba,ac⟩
    rcases le_total (B.home 13).card (C.home 13).card with bc|cb
    · exact ⟨_,_,_,P.rot,bc,ca⟩
    · exact ⟨_,_,_,P.rot.rot.dual,cb,ba⟩

theorem low_impossible (full : (A.home 13).card = 13) :
    A.inside (B.home 13) 13 = 0 ∧ A.inside (C.home 13) 13 = 0 := by
  have h := P.balance (k:=13) le_rfl (by decide) (Nat.zero_le _)
  have h1 : A.front (B.home 13) 13 0 = 0 := by omega
  have blocked (D : Leg s) (U : Finset α) (o : Outward D U) (sub : U ⊆ s)
      (zero : D.front U 13 0 = 0) : D.inside U 13 = 0 := by
    by_contra! ne
    obtain ⟨t,x,y,e,hx,_,g⟩ := D.mass_pos.mp (show 0 < D.inside U 13 from Nat.pos_of_ne_zero ne)
    have h := D.exchange e
    have inc := D.inc_front sub hx (t:=t) 12 (by omega)
    simp only [Nat.reduceAdd] at inc
    have := Outward.monotone o 13 (Nat.zero_le t) e.1.le
    omega
  have rev : A.rev.front (C.home 13) 13 0 = 0 := by
    rw [A.rev_front (Nat.zero_le _),Nat.sub_zero]
    have := P.balance (k:=13) le_rfl (by decide) le_rfl
    omega
  have h3 := blocked A.rev _ P.left (C.home_sub 13) rev
  rw [Leg.inside_rev] at h3
  exact ⟨blocked A _ P.right (B.home_sub 13) h1,h3⟩

end Frame78

theorem Word.threshold78 (w : Sweep s) (n : s.card = 32) (ub : H32.Retain.Thirty α)
    (high : 78 ≤ w.count (fun g => g=16)) :
    ∃ (T : Trim w) (D E F : Leg T.core), Frame78 13 D E F ∧
      (D.home 13).card ≤ (E.home 13).card ∧ (E.home 13).card ≤ (F.home 13).card ∧
      (D.home 13).card + (E.home 13).card + (F.home 13).card + (spare 13 D E F).card = 29 ∧
      (spare 13 D E F).card + used 13 D E F ≤ 3 ∧
      147 + (spare 13 D E F).card*(19+(spare 13 D E F).card) ≤
        win78 D E F + win78 E F D + win78 F D E +
        3*(16+(spare 13 D E F).card) + 4*Lengths.pairs (spare 13 D E F).card := by
  obtain ⟨T,h⟩ := w.frame78 n ub high
  obtain ⟨D,E,F,p,l,r⟩ := h.sorted78
  exact ⟨T,D,E,F,p,l,r,p.population,p.usage,p.required78⟩

end
end H30
