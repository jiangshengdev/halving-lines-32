module

public import Sharp.Common

@[expose] public section

/-! Encoding free labels by increasing initial order, without choosing an
external enumeration of the ground type. Each value counts the group
predecessors of that free label. Opposite starts reverse the order. -/

namespace H30.Budget

def bar (k : Nat) (x : List Nat) : List Nat := x.reverse.map (fun v => k-v)

@[simp] theorem bar_length (k : Nat) (x : List Nat) : (bar k x).length = x.length := by
  simp [bar]

end H30.Budget

namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

variable {U Z : Finset α}

namespace Leg
variable (D : Leg s)

def vectorAt (U Z : Finset α) (i : Nat) :=
  ∑ z ∈ Z, if D.prior Z 0 z = i then D.prior U 0 z else 0

def vector (U Z : Finset α) := (List.range Z.card).map (D.vectorAt U Z)

@[simp] theorem vector_length (U Z : Finset α) : (D.vector U Z).length = Z.card := by
  simp [vector]

theorem vectorAt_eq (U : Finset α) (hz : z ∈ Z) (sub : Z ⊆ s) :
    D.vectorAt U Z (D.prior Z 0 z) = D.prior U 0 z := by
  unfold vectorAt
  rw [sum_eq_single_of_mem z hz, ite_eq_left rfl]
  exact fun _ hx ne => ite_eq_right fun e => ne (D.prior_inj sub 0 hx hz e)

theorem vector_get (U : Finset α) (hz : z ∈ Z) (sub : Z ⊆ s) :
    (D.vector U Z)[D.prior Z 0 z]? = some (D.prior U 0 z) := by
  rw [vector,List.getElem?_map,List.getElem?_range (D.prior_bound hz _)]
  exact congrArg some (D.vectorAt_eq U hz sub)

theorem vector_index (sub : Z ⊆ s) (hi : j < Z.card) :
    ∃ z ∈ Z, D.prior Z 0 z = j := by
  have hi' : j ∈ Z.image (D.prior Z 0) := by rw [D.prior_image sub]; exact mem_range.mpr hi
  exact mem_image.mp hi'

theorem vector_mem (sub : Z ⊆ s) {v : Nat} :
    v ∈ D.vector U Z ↔ ∃ z ∈ Z, D.prior U 0 z = v := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,h⟩
    have hi := (List.getElem?_eq_some_iff.mp h).choose
    rw [D.vector_length] at hi
    obtain ⟨z,hz,rfl⟩ := D.vector_index sub hi
    rw [D.vector_get U hz sub] at h
    exact ⟨z,hz,Option.some.inj h⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,D.vector_get U hz sub⟩

theorem vector_bound (sub : Z ⊆ s) (j : Nat) (hj : j ∈ D.vector U Z) : j ≤ U.card := by
  obtain ⟨z,_,rfl⟩ := (D.vector_mem sub).mp hj
  exact card_le_card (filter_subset _ _)

theorem vector_mono (U : Finset α) (sub : Z ⊆ s) :
    (D.vector U Z).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj h
  have hi' := hi
  have hj' := hj
  rw [D.vector_length] at hi' hj'
  obtain ⟨x,hx,hxi⟩ := D.vector_index sub hi'
  obtain ⟨y,hy,hyj⟩ := D.vector_index sub hj'
  subst i j
  have a := D.vector_get U hx sub
  have b := D.vector_get U hy sub
  rw [List.getElem?_eq_getElem hi] at a
  rw [List.getElem?_eq_getElem hj] at b
  rw [Option.some.inj a,Option.some.inj b]
  have rel := (D.prior_cmp sub hx hy).mp h
  exact card_le_card fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,D.trans (mem_filter.mp m).2 rel⟩

end Leg

namespace Seam
variable (h : Seam C A)
include h

theorem opp_priors (sub : U ⊆ s) (hz : z ∈ s) :
    C.rev.prior U 0 z + A.prior U 0 z + hit (z ∈ U) = U.card := by
  have eq : (∑ x ∈ U, (hit (C.rev.start x z) + hit (A.start x z) + hit (x=z))) =
      ∑ _ ∈ U, (1:Nat) := by
    apply sum_congr rfl
    intro x hx
    rw [C.rev_start,h]
    by_cases e : x = z
    · subst x
      have n : ¬ A.start z z := fun r => A.ne r rfl
      rw [hit_no n,hit_yes rfl]
    · rw [hit_no e]
      rcases A.total 0 (sub hx) hz e with a|a
      · rw [hit_yes (show A.start x z from a),hit_no (show ¬A.start z x from A.asymm a)]
      · rw [hit_yes (show A.start z x from a),hit_no (show ¬A.start x z from A.asymm a)]
  rw [sum_add_distrib,sum_add_distrib,sum_hit,sum_hit,sum_hit,sum_const,nsmul_eq_mul,mul_one] at eq
  have c : (U.filter (fun x => x = z)).card = hit (z ∈ U) := by
    by_cases m : z ∈ U
    · rw [show U.filter (fun x => x=z) = {z} by ext x; simp; rintro rfl; exact m,
        card_singleton,hit_yes m]
    · rw [filter_false_of_mem (fun x n (e : x=z) => m (e ▸ n)),card_empty,hit_no m]
  rw [c] at eq
  exact eq

theorem vector_bar (us : U ⊆ s) (zs : Z ⊆ s) (d : Disjoint U Z) :
    C.rev.vector U Z = Budget.bar U.card (A.vector U Z) := by
  apply List.ext_getElem?
  intro i
  by_cases lo : i < Z.card
  · obtain ⟨z,hz,rfl⟩ := C.rev.vector_index zs lo
    have a := h.opp_priors us (zs hz)
    have b := h.opp_priors zs (zs hz)
    rw [hit_yes hz] at b
    rw [hit_no (disjoint_left.mp d.symm hz)] at a
    have l : C.rev.prior Z 0 z < (A.vector U Z).length := by rw [A.vector_length]; exact lo
    rw [C.rev.vector_get U hz zs,Budget.bar,List.getElem?_map,List.getElem?_reverse l,
      A.vector_length,show Z.card-1-C.rev.prior Z 0 z = A.prior Z 0 z by omega,
      A.vector_get U hz zs]
    change some _ = some (U.card-A.prior U 0 z)
    exact congrArg some (by omega)
  · rw [List.getElem?_eq_none (by rw [C.rev.vector_length]; omega),
        List.getElem?_eq_none (by rw [Budget.bar_length,A.vector_length]; omega)]

end Seam

end
end H30
