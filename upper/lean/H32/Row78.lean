module
public import H32.Required78
public import Sharp.Vector
@[expose] public section

/-! Analytic cancellation of the free-label charges, simultaneously for
every nondecreasing vector. No enumeration of vectors is needed here. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {U Z : Finset α} {A B C : Leg s}
variable {S T d : Nat}

namespace Leg
variable (D : Leg s)

/-- At index j the available bonus is covered by the free labels whose
charge was capped below their predecessor count. The free labels with
more than j group predecessors form a suffix of their initial order. -/
theorem bonus_tick78 (zs : Z ⊆ s) (small : Z.card ≤ d) (start : d-Z.card ≤ S) (j : Nat) :
    min j (d-Z.card+(Z.filter fun z => j < D.prior U 0 z).card) - S ≤
      ∑ z ∈ Z, hit (d-D.prior Z 0 z ≤ j ∧ j < D.prior U 0 z) := by
  rw [sum_hit]
  by_cases h : ∃ z ∈ Z, j < D.prior U 0 z ∧ j < d-D.prior Z 0 z
  · obtain ⟨z,hz,p,q⟩ := h
    have sub : (Z.filter fun y => d-j-1 < D.prior Z 0 y) ⊆
        Z.filter fun y => d-D.prior Z 0 y ≤ j ∧ j < D.prior U 0 y := by
      intro y hy
      obtain ⟨m,n⟩ := mem_filter.mp hy
      have rel := (D.prior_cmp zs hz m (t:=0)).mp (by omega)
      have order : D.prior U 0 z ≤ D.prior U 0 y :=
        card_le_card fun _ hx =>
          mem_filter.mpr ⟨(mem_filter.mp hx).1,D.trans (mem_filter.mp hx).2 rel⟩
      exact mem_filter.mpr ⟨m,by omega,by omega⟩
    have low := card_le_card sub
    rw [D.prior_high zs] at low
    omega
  · have sub : (Z.filter fun z => j < D.prior U 0 z) ⊆
        Z.filter fun z => d-D.prior Z 0 z ≤ j ∧ j < D.prior U 0 z := by
      intro z hz
      obtain ⟨m,n⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨m,le_of_not_gt fun p => h ⟨z,m,n,p⟩,n⟩
    have := card_le_card sub
    omega

private theorem transpose78 (J : Finset Nat) (Z : Finset α) (f : Nat → α → Nat) :
    (∑ j ∈ J, ∑ z ∈ Z, f j z) = ∑ z ∈ Z, ∑ j ∈ J, f j z := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert x J hx ih =>
    simp only [sum_insert hx,sum_add_distrib,ih]

private theorem interval78 (k a b : Nat) :
    (∑ j ∈ range k, hit (a ≤ j ∧ j < b)) ≤ b-a := by
  rw [sum_hit,← card_range (b-a)]
  apply card_le_card_of_injOn (fun j => j-a)
  · intro x hx
    obtain ⟨_,lo,hi⟩ := mem_filter.mp hx
    exact mem_range.mpr (by change x-a < b-a; omega)
  · intro x hx y hy eq
    change x-a = y-a at eq
    obtain ⟨_,lo,_⟩ := mem_filter.mp hx
    obtain ⟨_,lo',_⟩ := mem_filter.mp hy
    omega

theorem bonus78 (U : Finset α) (zs : Z ⊆ s) (small : Z.card ≤ d) (start : d-Z.card ≤ S) :
    D.rowBonus U Z d S + D.charge U Z d ≤ ∑ z ∈ Z, D.prior U 0 z := by
  have h : D.rowBonus U Z d S ≤
      ∑ j ∈ range U.card, ∑ z ∈ Z, hit (d-D.prior Z 0 z ≤ j ∧ j < D.prior U 0 z) :=
    Rows.sum_mono fun j _ => D.bonus_tick78 zs small start j
  rw [transpose78] at h
  refine (Nat.add_le_add_right h _).trans ?_
  unfold charge
  rw [← sum_add_distrib]
  apply Rows.sum_mono
  intro z _
  have := interval78 U.card (d-D.prior Z 0 z) (D.prior U 0 z)
  omega

end Leg

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem sum_bonus78 (a : 16-(A.home 13).card-(spare 13 A B C).card ≤ S)
    (c : 16-(C.home 13).card-(spare 13 A B C).card ≤ T) :
    A.rowBonus (B.home 13) (spare 13 A B C) (16-(A.home 13).card) S +
    C.rev.rowBonus (B.home 13) (spare 13 A B C) (16-(C.home 13).card) T +
    costs78 A B C ≤ (B.home 13).card*(spare 13 A B C).card := by
  have sub : spare 13 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have := P.few
  have := P.cap
  have := P.rot.rot.cap
  have l := A.bonus78 (B.home 13) sub (by omega) a
  have r := C.rev.bonus78 (B.home 13) sub (by omega) c
  have eq : (∑ z ∈ spare 13 A B C, C.rev.prior (B.home 13) 0 z) +
      (∑ z ∈ spare 13 A B C, A.prior (B.home 13) 0 z) =
      (B.home 13).card*(spare 13 A B C).card := by
    have ct : (∑ _ ∈ spare 13 A B C, (B.home 13).card) =
        (B.home 13).card*(spare 13 A B C).card := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
    rw [← sum_add_distrib,← ct]
    apply sum_congr rfl
    intro z hz
    have d := P.ca.opp_priors (B.home_sub 13) (sub hz)
    rw [hit_no (mem_spare.mp hz).2.2.1,Nat.add_zero] at d
    exact d
  unfold costs78
  omega

theorem raw_row78 (a : 16-(A.home 13).card-(spare 13 A B C).card ≤ S)
    (c : 16-(C.home 13).card-(spare 13 A B C).card ≤ T)
    (hs : 3 + C.inside (B.home 13) 13 ≤ S)
    (ht : 3 + A.inside (B.home 13) 13 ≤ T)
    (joint : (B.home 13).card + 2 +
      max (A.inside (B.home 13) 13) (C.inside (B.home 13) 13) ≤ S+T) :
    earned 13 A B C + Lengths.pairs ((B.home 13).card-S) + Lengths.pairs ((B.home 13).card-T) ≤
    Lengths.pairs (B.home 13).card + (B.home 13).card*(spare 13 A B C).card := by
  have h := P.row_bound hs ht joint
  have t := P.sum_bonus78 a c
  unfold earned
  unfold costs78 at t
  simp only [Nat.reduceAdd] at h ⊢
  omega

end Frame78
end
end H30

namespace H30.Budget78
open Finset

def thresholds (k a b m e f : Nat) : Nat × Nat :=
  let l := max (16-a-m) (3+f)
  let r := max (16-b-m) (3+e)
  let total := k+2+max e f
  if l ≤ r then (l,max r (total-l)) else (max l (total-r),r)

def price (k a b m e f : Nat) : Nat :=
  let (l,r) := thresholds k a b m e f
  Lengths.pairs k + k*m - Lengths.pairs (k-l) - Lengths.pairs (k-r)

theorem admissible (k a b m e f : Nat) :
    let (l,r) := thresholds k a b m e f
    16-a-m ≤ l ∧ 16-b-m ≤ r ∧ 3+f ≤ l ∧ 3+e ≤ r ∧ k+2+max e f ≤ l+r := by
  unfold thresholds
  dsimp only
  split <;> dsimp only <;> omega

end H30.Budget78

namespace H30.Frame78
open Budget78
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}
variable (P : Frame78 13 A B C)
include P

theorem row78 :
    earned 13 A B C ≤ price (B.home 13).card (A.home 13).card (C.home 13).card
      (spare 13 A B C).card (A.inside (B.home 13) 13) (C.inside (B.home 13) 13) := by
  have h := admissible (B.home 13).card (A.home 13).card (C.home 13).card
    (spare 13 A B C).card (A.inside (B.home 13) 13) (C.inside (B.home 13) 13)
  unfold price
  generalize thresholds _ _ _ _ _ _ = x at h ⊢
  obtain ⟨l,r⟩ := x
  dsimp only at h ⊢
  obtain ⟨a,c,hs,ht,joint⟩ := h
  have := P.raw_row78 a c hs ht joint
  omega

theorem win_row78 :
    win78 A B C ≤ price (B.home 13).card (A.home 13).card (C.home 13).card
      (spare 13 A B C).card (A.inside (B.home 13) 13) (C.inside (B.home 13) 13) :=
  (min_le_left _ _).trans P.row78

end
end H30.Frame78
