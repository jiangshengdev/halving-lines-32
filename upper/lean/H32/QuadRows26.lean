module
public import H32.Spare26
@[expose] public section

/-! Charge cancellation at four consecutive heights. This extends the
width-four row bound to one free label and one possible low step. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {r : Nat}
variable {D : Leg s} {U Z : Finset α}
variable {M N : Finset (α × α)} {S T : Nat}

namespace Share
variable (h : Share D U M N)
include h

theorem charge_quad_spare (sub : U ⊆ s) (o : Outward D U)
    (allow : 4 + D.inside U r + (U.card-(S+1)) ≤ T)
    (cap : Nat)
    (prior : ∀ y ∈ U, ∀ t, t ≤ D.len → quad r (D.rank t y) →
      D.prior U t y ≤ cap-Z.card+(Z.filter fun z => D.prior U 0 y < D.prior U 0 z).card) :
    D.quadArea U r + (∑ x ∈ U, (Rows.row M x - T)) + Lengths.pairs (U.card-S) ≤
    M.card + (∑ y ∈ U, (Rows.row N y - S)) + D.rowBonus U Z cap S := by
  let bonus := fun j => min j (cap-Z.card+(Z.filter fun z => j < D.prior U 0 z).card) - S
  have hT : 4 + D.inside U r + (U.filter fun y => S < D.prior U 0 y).card ≤ T := by
    rw [D.prior_high sub]; exact allow
  have columns : ∀ y ∈ U,
      Rows.col (D.swaps U (quad r)) y + min S (Rows.row N y) ≤ S + bonus (D.prior U 0 y) := by
    intro y hy
    rcases h.col_witness_wide (quad r) y with no|⟨t,x,e,g,n⟩
    · omega
    have high := n.trans (prior y hy t e.1.le g)
    have init : Rows.col (D.swaps U (quad r)) y + Rows.row N y ≤ D.prior U 0 y := by
      rw [← h.partition y hy]
      exact Nat.add_le_add_right (card_le_card (filter_subset_filter _ (h.covers_wide (quad r)))) _
    unfold bonus
    omega
  have p := Rows.bound U M (D.swaps U (quad r)) (Rows.row N) (D.prior U 0)
    (fun y => bonus (D.prior U 0 y)) (4+D.inside U r) T S h.sub (h.covers_wide (quad r))
    h.partition (fun x _ => D.row_cap_quad (quad r) (fun _ g => g) sub o x) columns hT
  rw [D.prior_sum sub,← D.internal_card] at p
  have sum : D.rowBonus U Z cap S = ∑ y ∈ U, bonus (D.prior U 0 y) := by
    unfold Leg.rowBonus
    rw [← D.prior_image sub 0]
    exact sum_image (s:=U) (g:=D.prior U 0) (f:=bonus)
      (fun _ hx _ hy => D.prior_inj sub 0 hx hy)
  rw [sum]
  exact p

end Share

namespace Layer26
variable (P : Layer26 r A B C)
include P
theorem row_side (h : Share A (B.home r) M N)
    (allow : 4 + A.inside (B.home r) r + ((B.home r).card-(S+1)) ≤ T) :
    A.quadArea (B.home r) r + (∑ x ∈ B.home r, (Rows.row M x - T)) +
      Lengths.pairs ((B.home r).card-S) ≤
    M.card + (∑ y ∈ B.home r, (Rows.row N y - S)) +
      A.rowBonus (B.home r) (spare r A B C) (r+4-(A.home r).card) S := by
  apply h.charge_quad_spare (B.home_sub r) P.right allow
  intro y hy t ht g
  obtain ⟨lo,hi⟩ := g
  have balance := P.balance (show r ≤ A.rank t y by omega) hi ht
  have sub : spare r A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have dis : Disjoint (B.home r) (spare r A B C) :=
    disjoint_left.mpr fun _ m z => (mem_spare.mp z).2.2.1 m
  have := Outward.front_or_later P.right (B.home_sub r) sub dis hy ht
  rw [A.prior_eq (B.home_sub r) (B.home_sub r hy)]
  omega

/-- Inequality (2). Both triangular losses are kept on the left so there
is no need to make a convention about negative differences. -/
theorem row_bound (hs : 4 + C.inside (B.home r) r ≤ S)
    (ht : 4 + A.inside (B.home r) r ≤ T)
    (hst : (B.home r).card + 3 + max (A.inside (B.home r) r) (C.inside (B.home r) r) ≤ S+T) :
    A.quadArea (B.home r) r + C.quadArea (B.home r) r +
      Lengths.pairs ((B.home r).card-S) + Lengths.pairs ((B.home r).card-T) ≤
    Lengths.pairs (B.home r).card +
      A.rowBonus (B.home r) (spare r A B C) (r+4-(A.home r).card) S +
      C.rev.rowBonus (B.home r) (spare r A B C) (r+4-(C.home r).card) T := by
  obtain ⟨M,N,h,k⟩ := P.toChain.assign (B.home r)
  have first := P.row_side (S:=S) (T:=T) h (by omega)
  have second := P.rot.rot.dual.row_side (S:=T) (T:=S) k
    (by simp only [Leg.rev_home,Leg.inside_rev]; omega)
  rw [spare_dual,spare_rot,spare_rot] at second
  simp only [Leg.rev_home,Leg.quadArea_rev] at second
  have total := h.total (B.home_sub r)
  omega

end Layer26
namespace Layer26
variable (P : Layer26 11 A B C)
include P
theorem sum_bonus26 (few : (spare 11 A B C).card ≤ 1) (a : 15-(A.home 11).card-(spare 11 A B C).card ≤ S)
    (c : 15-(C.home 11).card-(spare 11 A B C).card ≤ T) :
    A.rowBonus (B.home 11) (spare 11 A B C) (15-(A.home 11).card) S +
    C.rev.rowBonus (B.home 11) (spare 11 A B C) (15-(C.home 11).card) T +
    cost26 A B C 11 ≤ (B.home 11).card*(spare 11 A B C).card := by
  have sub : spare 11 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have := P.cap
  have := P.rot.rot.cap
  have l := A.bonus78 (B.home 11) sub (by omega) a
  have r := C.rev.bonus78 (B.home 11) sub (by omega) c
  have eq : (∑ z ∈ spare 11 A B C, C.rev.prior (B.home 11) 0 z) +
      (∑ z ∈ spare 11 A B C, A.prior (B.home 11) 0 z) =
      (B.home 11).card*(spare 11 A B C).card := by
    have ct : (∑ _ ∈ spare 11 A B C, (B.home 11).card) =
        (B.home 11).card*(spare 11 A B C).card := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
    rw [← sum_add_distrib,← ct]
    apply sum_congr rfl
    intro z hz
    have d := P.ca.opp_priors (B.home_sub 11) (sub hz)
    rw [hit_no (mem_spare.mp hz).2.2.1,Nat.add_zero] at d
    exact d
  simp only [cost26,Nat.reduceAdd]
  omega

theorem raw_row26 (few : (spare 11 A B C).card ≤ 1) (a : 15-(A.home 11).card-(spare 11 A B C).card ≤ S)
    (c : 15-(C.home 11).card-(spare 11 A B C).card ≤ T)
    (hs : 4 + C.inside (B.home 11) 11 ≤ S)
    (ht : 4 + A.inside (B.home 11) 11 ≤ T)
    (joint : (B.home 11).card + 3 +
      max (A.inside (B.home 11) 11) (C.inside (B.home 11) 11) ≤ S+T) :
    internal26 A B C 11 + cost26 A B C 11 + Lengths.pairs ((B.home 11).card-S) + Lengths.pairs ((B.home 11).card-T) ≤
    Lengths.pairs (B.home 11).card + (B.home 11).card*(spare 11 A B C).card := by
  have h := P.row_bound hs ht joint
  have t := P.sum_bonus26 few a c
  unfold internal26

  simp only [Nat.reduceAdd] at h ⊢
  omega

end Layer26
end
end H30
