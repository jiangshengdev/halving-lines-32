module

public import Sharp.SortCopy

@[expose] public section

/-! Stable sorting by column leaves the entire band in chronological order,
even when other letters move between its events. -/
namespace H30
noncomputable section
open Finset H30.Finite
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s}
variable {r g t u k : Nat} {x y z v w : α}


namespace Commute
variable {β : Type} {κ : β → Nat} {xs ys : List β}

theorem Stable.unique (p : xs.Perm ys) (st : Stable κ xs ys)
    (l : xs.Pairwise fun x y => κ x ≤ κ y) (r : ys.Pairwise fun x y => κ x ≤ κ y) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact List.Perm.nil_eq p
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (by have := p.length_eq; simp at this)
    | cons y ys =>
      obtain ⟨le,lt⟩ := List.pairwise_cons.mp l
      obtain ⟨ge,gt⟩ := List.pairwise_cons.mp r
      have ky : κ x ≤ κ y := by
        rcases List.mem_cons.mp (p.mem_iff.mpr List.mem_cons_self) with e|h
        · rw [e]
        · exact le y h
      have kx : κ y ≤ κ x := by
        rcases List.mem_cons.mp (p.mem_iff.mp List.mem_cons_self) with e|h
        · rw [e]
        · exact ge x h
      have k : κ y = κ x := le_antisymm kx ky
      have head := st (κ x)
      simp only [List.filter_cons,k,beq_self_eq_true,ite_true,List.cons.injEq] at head
      obtain ⟨rfl,_⟩ := head
      apply congrArg (List.cons x)
      apply ih (List.Perm.cons_inv p) _ lt gt
      intro c
      have a := st c
      simp only [List.filter_cons] at a
      split at a
      · exact (List.cons.inj a).2
      · exact a

theorem Stable.filter_eq (p : xs.Perm ys) (st : Stable κ xs ys) (b : β → Bool)
    (l : xs.Pairwise fun x y => b x = true → b y = true → κ x ≤ κ y)
    (r : ys.Pairwise fun x y => κ x ≤ κ y) :
    xs.filter b = ys.filter b := by
  refine Stable.unique (p.filter b) ?_ ?_ (r.filter b)
  · intro c
    rw [List.filter_filter,List.filter_filter]
    have h := congrArg (List.filter b) (st c)
    simp only [List.filter_filter] at h
    simpa only [Bool.and_comm] using h
  · exact (l.filter b).imp_of_mem
      (fun {_ _} hx hy a => a (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2)

end Commute

/-- Within a half-period path, the active hits of a face are a list of
physical gate, local gate pairs with repetitions and their order retained. -/
def faceScript (side : Bool) (hs : List Hit) :=
  ((hs.filter Hit.three).filter fun h => h.second == side).map fun h => (h.g,h.i)

/-- Count the internal low steps on one active face. -/
def faceLow (side : Bool) (hs : List Hit) :=
  hs.countP fun h => h.second == side && h.g == 12

@[simp] theorem faceScript_append (side : Bool) (as bs : List Hit) :
    faceScript side (as ++ bs) = faceScript side as ++ faceScript side bs := by
  simp only [faceScript,List.filter_append,List.map_append]

@[simp] theorem faceLow_append (side : Bool) (as bs : List Hit) :
    faceLow side (as ++ bs) = faceLow side as + faceLow side bs :=
  List.countP_append

@[simp] theorem three_append (as bs : List Hit) :
    three (as ++ bs) = three as + three bs := List.countP_append

theorem hit_three_eq {h : Hit} : h.three = true ↔ wide 12 h.g := by
  simp only [Hit.three,decide_eq_true_eq,wide,Nat.reduceAdd]

namespace Leg
variable (D : Leg s)
variable {emit : Nat → α → Hit} {side : Bool}

theorem copy_zero (P : Hit → Bool)
    (absent : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U → P (emit t y) = false) :
    (D.copyAt U emit D.len).countP P = 0 := by
  rw [D.copy_count _ _ _ (fun _ => False) (by
    intro t x y e hx hy
    simp only [absent e hx hy,Bool.false_eq_true])]
  apply span.zero (Nat.zero_le _)
  intro t _ _
  exact hit_no fun ⟨_,_,_,_,_,h⟩ => h

theorem copy_script
    (ok : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U →
        ((emit t y).three = true ∧ (emit t y).second = side ↔ wide 12 (D.rank t y)) ∧
        (wide 12 (D.rank t y) → (emit t y).g = D.rank t y ∧ (emit t y).i = D.prior U t y))
    (n : Nat) : faceScript side (D.copyAt U emit n) = D.trail U 12 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases picked : ∃ x y, D.step n x y ∧ x ∈ U ∧ y ∈ U
    · obtain ⟨x,y,e,hx,hy⟩ := picked
      rw [D.copy_step emit e hx hy,faceScript_append,ih,D.trail_step _ e hx hy]
      obtain ⟨h,g⟩ := ok e hx hy
      by_cases b : wide 12 (D.rank n y)
      · obtain ⟨yes,s⟩ := h.mpr b
        rw [ite_eq_left b]
        simp only [faceScript,List.filter_cons,List.filter_nil,yes,s,beq_self_eq_true,
          ite_true,List.map_cons,List.map_nil,(g b).1,(g b).2]
      · rw [ite_eq_right b]
        by_cases a : (emit n y).three = true
        · have ne : (emit n y).second ≠ side := fun u => b (h.mp ⟨a,u⟩)
          simp [faceScript,a,ne]
        · simp [faceScript,a]
    · rw [D.copy_idle _ picked,D.trail_idle _ picked,ih]

theorem copy_no_script
    (absent : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U →
      (emit t y).three = true → (emit t y).second ≠ side)
    (n : Nat) : faceScript side (D.copyAt U emit n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases picked : ∃ x y, D.step n x y ∧ x ∈ U ∧ y ∈ U
    · obtain ⟨x,y,e,hx,hy⟩ := picked
      rw [D.copy_step emit e hx hy,faceScript_append,ih]
      by_cases a : (emit n y).three = true
      · simp [faceScript,a,absent e hx hy a]
      · simp [faceScript,a]
    · rw [D.copy_idle _ picked,ih]

end Leg
end
end H30
