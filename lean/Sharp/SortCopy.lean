module

public import Sharp.SortDepth

@[expose] public section

/-! A chronological log of all internal exchanges. It is canonical so that
counts, subsequences and arc synchronizations refer to the very same path.
The walk construction follows H30.Trace.extract. -/
namespace H30
noncomputable section
open Finset H30.Finite
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s}
variable {r g t u k : Nat} {x y z v w : α}

namespace Leg
variable (D : Leg s) {β : Type}

def copyAt (U : Finset α) (emit : Nat → α → β) : Nat → List β
  | 0 => []
  | t+1 =>
    if h : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U then
      copyAt U emit t ++ [emit t h.choose_spec.choose]
    else copyAt U emit t

theorem copy_step (emit : Nat → α → β) (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    D.copyAt U emit (t+1) = D.copyAt U emit t ++ [emit t y] := by
  have h : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U := ⟨x,y,e,hx,hy⟩
  rw [copyAt,dite_eq_left h,(D.single h.choose_spec.choose_spec.1 e).2]

theorem copy_idle (emit : Nat → α → β)
    (off : ¬ ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U) :
    D.copyAt U emit (t+1) = D.copyAt U emit t := by rw [copyAt,dite_eq_right off]

theorem copy_written (sub : U ⊆ s) (lab : α → Nat) (emit : Nat → α → Hit) (R : Hit → Hit → Prop)
    (rise : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U → lab x < lab y)
    (slot : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U → (emit t y).i = D.prior U t y)
    (order : ∀ {t x y j v z}, D.step t x y → x ∈ U → y ∈ U →
        D.step j v z → v ∈ U → z ∈ U → t < j → R (emit t y) (emit j z)) :
    D.Written U lab emit R D.len (D.copyAt U emit D.len) := by
  refine along (Nat.zero_le D.len) (fun t => D.Written U lab emit R t (D.copyAt U emit t))
    ⟨.nil,.nil,by rw [span.same];rfl,by simp [copyAt]⟩ ?_
  intro t _ ht w
  by_cases picked : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U
  · obtain ⟨x,y,e,hx,hy⟩ := picked
    have a := D.state_step sub lab e hx hy (rise e hx hy)
    have last : Commute.Walk U.card Hit.i (D.state U lab t) [emit t y] (D.state U lab (t+1)) := by
      rw [a.2.2.2]
      apply Commute.Walk.cons
      · rw [slot e hx hy];exact a.1
      · rw [slot e hx hy];exact a.2.1
      · rw [slot e hx hy];exact a.2.2.1
      · rw [slot e hx hy];exact .nil
    rw [D.copy_step emit e hx hy]
    refine ⟨w.path.append last,List.pairwise_append.mpr
      ⟨w.order,List.pairwise_singleton _ _,?_⟩,?_,?_⟩
    · intro p hp q hq
      obtain ⟨j,u,v,jt,d,hu,hv,rfl⟩ := w.source p hp
      rw [List.mem_singleton.mp hq]
      exact order d hu hv e hx hy jt
    · rw [mid_append,mid_one,w.count,span.succ (Nat.zero_le t),D.tally_step emit e hx hy]
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · obtain ⟨j,u,v,jt,d,hu,hv,eq⟩ := w.source p h
        exact ⟨j,u,v,by omega,d,hu,hv,eq⟩
      · exact ⟨t,x,y,by omega,e,hx,hy,List.mem_singleton.mp h⟩
  · rw [D.copy_idle emit picked]
    refine ⟨?_,w.order,?_,?_⟩
    · rw [D.state_eq sub lab ht picked]
      exact w.path
    · have off : D.tally U emit t = 0 :=
        hit_no fun ⟨x,y,e,hx,hy,_⟩ => picked ⟨x,y,e,hx,hy⟩
      rw [span.succ (Nat.zero_le _),off,Nat.add_zero,w.count]
    · intro p hp
      obtain ⟨j,u,v,jt,d,hu,hv,eq⟩ := w.source p hp
      exact ⟨j,u,v,by omega,d,hu,hv,eq⟩



theorem copy_count (U : Finset α) (emit : Nat → α → β) (pick : β → Bool) (P : Nat → Prop)
    (ok : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U →
      (pick (emit t y) = true ↔ P (D.rank t y))) :
    (D.copyAt U emit D.len).countP pick = D.internal U P := by
  let F := fun (x y : α) (g : Nat) => x ∈ U ∧ y ∈ U ∧ P g
  refine along (Nat.zero_le D.len)
    (fun t => (D.copyAt U emit t).countP pick = span 0 t (D.atom F))
    (by rw [span.same];rfl) ?_
  intro t _ _ ih
  rw [span.succ (Nat.zero_le _),← ih]
  by_cases picked : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U
  · obtain ⟨x,y,e,hx,hy⟩ := picked
    rw [D.copy_step emit e hx hy,List.countP_append,D.atom_step e]
    simp only [List.countP_cons,List.countP_nil,F,hx,hy,true_and,hit,ok e hx hy,Nat.zero_add]
  · have off : D.atom F t = 0 := hit_no fun ⟨x,y,e,m,n,_⟩ => picked ⟨x,y,e,m,n⟩
    rw [D.copy_idle emit picked,off,Nat.add_zero]

/-- One arc's band script with each actual physical gate followed by its
one-based local index, in the leg's own direction. -/
def trail (U : Finset α) (r n : Nat) :=
  (D.copyAt U (fun t y => (D.rank t y,D.prior U t y)) n).filter fun p =>
    decide (r+1 ≤ p.1 ∧ p.1 ≤ r+3)

@[simp] theorem trail_start (U : Finset α) (r : Nat) : D.trail U r 0 = [] := rfl

theorem trail_step (r : Nat) (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    D.trail U r (t+1) = D.trail U r t ++
      if wide r (D.rank t y) then [(D.rank t y,D.prior U t y)] else [] := by
  unfold trail
  rw [D.copy_step _ e hx hy,List.filter_append]
  simp only [List.filter_cons,List.filter_nil,decide_eq_true_eq,wide]
  split <;> rename_i htest <;> simp [htest]

theorem trail_idle (r : Nat) (off : ¬ ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U) :
    D.trail U r (t+1) = D.trail U r t := by unfold trail;rw [D.copy_idle _ off]

theorem reverse_trail (U : Finset α) (r : Nat) :
    D.rev.trail U r D.rev.len = (D.trail U r D.len).reverse := by
  suffices h : ∀ t, t ≤ D.len → D.rev.trail U r (D.len-t) ++ (D.trail U r t).reverse =
      D.rev.trail U r D.len by
    simpa only [rev_len,Nat.sub_self,trail_start,List.nil_append] using (h _ le_rfl).symm
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← ih (by omega),show D.len-t=D.len-(t+1)+1 by omega]
    by_cases picked : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U
    · obtain ⟨x,y,e,hx,hy⟩ := picked
      rw [D.trail_step _ e hx hy,show D.len-(t+1)=D.len-1-t by omega,
        D.rev.trail_step _ (D.back_step e) hy hx,D.same_gate e,(D.rev_offset e hx hy).2,
        List.reverse_append,List.append_assoc]
      split <;> simp
    · have off : ¬ ∃ x y, D.rev.step (D.len-(t+1)) x y ∧ x ∈ U ∧ y ∈ U := by
        rintro ⟨x,y,e,hx,hy⟩
        rw [D.rev_step (by omega),show D.len-1-(D.len-(t+1))=t by omega] at e
        exact picked ⟨y,x,e,hy,hx⟩
      rw [D.trail_idle _ picked,D.rev.trail_idle _ off]

end Leg
end
end H30
