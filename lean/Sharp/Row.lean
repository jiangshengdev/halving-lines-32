module

public import Sharp.Common
public import Sharp.RowPartner

@[expose] public section

/-!
The two-sided row/column bound with free labels. The summation uses
H30.Rows.bound and H30.Share.total. In each nonempty column we count
the free labels forced to be in front at its first wide-band meeting.
-/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

variable {D : Leg s} {U Z : Finset α}
variable {M N : Finset (α × α)} {S T : Nat}

namespace Outward

/-- Every outsider now behind a given group label started behind that label.
Its initial group predecessor count therefore strictly exceeds that label's
initial index. All other outsiders take space in the current prefix. -/
theorem front_or_later (o : Outward D U) (sub : U ⊆ s) (zs : Z ⊆ s)
    (dis : Disjoint U Z) (hy : y ∈ U) (ht : t ≤ D.len) :
    Z.card ≤ D.front Z (D.rank t y) t +
      (Z.filter fun z => D.prior U 0 y < D.prior U 0 z).card := by
  let p := fun z => D.prior U 0 y < D.prior U 0 z
  have h : Z.filter (fun z => ¬ p z) ⊆ Z.filter (fun z => D.rank t z < D.rank t y) := by
    intro z hz
    obtain ⟨m,n⟩ := mem_filter.mp hz
    have out : z ∉ U := disjoint_left.mp dis.symm m
    have lt := (D.total t (zs m) (sub hy) (fun e => out (e.symm ▸ hy))).resolve_right
      (fun a => n (D.prior_lt hy (o.precedes hy out (Nat.zero_le _) ht a)))
    exact mem_filter.mpr ⟨m,D.rank_lt lt⟩
  have e := card_filter_add_card_filter_not (s:=Z) p
  rw [← e, Nat.add_comm]
  exact Nat.add_le_add_right (card_le_card h) _

end Outward

namespace Share
variable (h : Share D U M N)
include h

/-- One side, with an upper bound on the number of group predecessors at
each active column's first hit. -/
theorem charge_wide (sub : U ⊆ s) (o : Outward D U)
    (allow : 3 + D.inside U r + (U.card-(S+1)) ≤ T)
    (cap : Nat)
    (prior : ∀ y ∈ U, ∀ t, t ≤ D.len → wide r (D.rank t y) →
      D.prior U t y ≤ cap-Z.card+(Z.filter fun z => D.prior U 0 y < D.prior U 0 z).card) :
    D.area U r + (∑ x ∈ U, (Rows.row M x - T)) + Lengths.pairs (U.card-S) ≤
    M.card + (∑ y ∈ U, (Rows.row N y - S)) + D.rowBonus U Z cap S := by
  let bonus := fun j => min j (cap-Z.card+(Z.filter fun z => j < D.prior U 0 z).card) - S
  have hT : 3 + D.inside U r + (U.filter fun y => S < D.prior U 0 y).card ≤ T := by
    rw [D.prior_high sub]; exact allow
  have columns : ∀ y ∈ U,
      Rows.col (D.swaps U (wide r)) y + min S (Rows.row N y) ≤ S + bonus (D.prior U 0 y) := by
    intro y hy
    rcases h.col_witness_wide (wide r) y with no|⟨t,x,e,g,n⟩
    · omega
    have high := n.trans (prior y hy t e.1.le g)
    have init : Rows.col (D.swaps U (wide r)) y + Rows.row N y ≤ D.prior U 0 y := by
      rw [← h.partition y hy]
      exact Nat.add_le_add_right (card_le_card (filter_subset_filter _ (h.covers_wide (wide r)))) _
    unfold bonus
    omega
  have p := Rows.bound U M (D.swaps U (wide r)) (Rows.row N) (D.prior U 0)
    (fun y => bonus (D.prior U 0 y)) (3+D.inside U r) T S h.sub (h.covers_wide (wide r))
    h.partition (fun x _ => D.row_cap_wide (wide r) (fun _ g => g) sub o x) columns hT
  rw [D.prior_sum sub,← D.internal_card] at p
  have sum : D.rowBonus U Z cap S = ∑ y ∈ U, bonus (D.prior U 0 y) := by
    unfold Leg.rowBonus
    rw [← D.prior_image sub 0]
    exact sum_image (s:=U) (g:=D.prior U 0) (f:=bonus)
      (fun _ hx _ hy => D.prior_inj sub 0 hx hy)
  rw [sum]
  exact p

end Share

namespace Scene
variable (P : Scene r A B C)
include P

theorem row_side (h : Share A (B.home r) M N)
    (allow : 3 + A.inside (B.home r) r + ((B.home r).card-(S+1)) ≤ T) :
    A.area (B.home r) r + (∑ x ∈ B.home r, (Rows.row M x - T)) +
      Lengths.pairs ((B.home r).card-S) ≤
    M.card + (∑ y ∈ B.home r, (Rows.row N y - S)) +
      A.rowBonus (B.home r) (spare r A B C) (r+3-(A.home r).card) S := by
  apply h.charge_wide (B.home_sub r) P.right allow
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
theorem row_bound (hs : 3 + C.inside (B.home r) r ≤ S)
    (ht : 3 + A.inside (B.home r) r ≤ T)
    (hst : (B.home r).card + 2 + max (A.inside (B.home r) r) (C.inside (B.home r) r) ≤ S+T) :
    A.area (B.home r) r + C.area (B.home r) r +
      Lengths.pairs ((B.home r).card-S) + Lengths.pairs ((B.home r).card-T) ≤
    Lengths.pairs (B.home r).card +
      A.rowBonus (B.home r) (spare r A B C) (r+3-(A.home r).card) S +
      C.rev.rowBonus (B.home r) (spare r A B C) (r+3-(C.home r).card) T := by
  obtain ⟨M,N,h,k⟩ := P.toChain.assign (B.home r)
  have first := P.row_side (S:=S) (T:=T) h (by omega)
  have second := P.rot.rot.dual.row_side (S:=T) (T:=S) k
    (by simp only [Leg.rev_home,Leg.inside_rev]; omega)
  rw [spare_dual,spare_rot,spare_rot] at second
  simp only [Leg.rev_home,Leg.area_rev] at second
  have total := h.total (B.home_sub r)
  omega

end Scene
end
end H30
