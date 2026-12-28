module

public import Sharp.Common

@[expose] public section

/-! Count all permanent residents plus the preceding outsiders not resident on
this arc. Clamping the ordinary physical offset from below by the population
would only preserve gates strictly above the low gate. The corrected offset
also preserves low counts. -/
namespace H30
noncomputable section
open Finset H30.Finite
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s}
variable {r g t u k : Nat} {x y z v w : α}

namespace Leg
variable (D : Leg s)

/-- Nonresident outsiders, the labels allowed to change the shift. -/
def others (r : Nat) (U : Finset α) := s \ (D.home r ∪ U)

@[simp] theorem mem_others : z ∈ D.others r U ↔ z ∈ s ∧ z ∉ D.home r ∧ z ∉ U := by
  simp [others,not_or]

theorem others_sub (r : Nat) (U : Finset α) : D.others r U ⊆ s := sdiff_subset

/-- Column shift at an internal exchange with right label y. -/
def depth (r : Nat) (U : Finset α) (t : Nat) (y : α) :=
  min (r+3) ((D.home r).card + D.prior (D.others r U) t y)

theorem depth_le : D.depth r U t y ≤ r+3 := min_le_left _ _

theorem depth_ge (cap : (D.home r).card ≤ r) :
    (D.home r).card ≤ D.depth r U t y := by unfold depth;omega

theorem flip_depth (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    D.rev.depth r U (D.len-1-t) x = D.depth r U t y := by
  obtain ⟨xs,ys⟩ := D.domain e.2.1
  have len := e.1
  have xn : x ∉ D.others r U := fun h => (D.mem_others.mp h).2.2 hx
  have yn : y ∉ D.others r U := fun h => (D.mem_others.mp h).2.2 hy
  have mov := D.front_step e (D.others r U) (D.rank t y)
  simp only [xn,yn,false_and,hit_no not_false,Nat.add_zero] at mov
  unfold depth
  rw [rev_home,show D.rev.others r U = D.others r U from rfl,
    D.rev.prior_eq (D.others_sub _ _) xs,D.same_gate e,D.rev_front (by omega),
    show D.len-(D.len-1-t) = t+1 by omega,←mov,D.prior_eq (D.others_sub _ _) ys]

/-- Outsiders in front of a group exchange precede its left slot as well.
Hence each has strictly fewer group predecessors. -/
theorem outsider_before (e : D.step t x y) (hx : x ∈ U)
    (zy : D.R t z y) :
    D.prior U t z < D.prior U t y := by
  apply card_lt_card
  constructor
  · intro p m
    obtain ⟨mu,q⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mu,D.trans q zy⟩
  · intro H
    have xz := (mem_filter.mp (H (mem_filter.mpr ⟨hx,e.2.1⟩))).2
    have := D.rank_lt xz
    have := D.rank_lt zy
    have := (D.exchange e).1
    omega

theorem outsider_decrease (o : Outward D U) (hz : z ∉ U) (tu : t ≤ u) (last : u ≤ D.len) :
    D.prior U u z ≤ D.prior U t z := by
  apply card_le_card
  intro p m
  obtain ⟨mu,q⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mu,o.precedes mu hz tu last q⟩

/-- A decrease of the corrected shift strictly separates the two local gates. -/
theorem depth_gap (o : Outward D U)
    (e : D.step t x y) (hx : x ∈ U)
    (f : D.step u v w) (hw : w ∈ U)
    (tu : t < u) (inv : D.depth r U u w < D.depth r U t y) :
    D.prior U u w + 1 < D.prior U t y := by
  by_contra! le
  have cnt : D.prior (D.others r U) t y ≤ D.prior (D.others r U) u w := by
    apply card_le_card
    intro z hz
    obtain ⟨m,zy⟩ := mem_filter.mp hz
    obtain ⟨zs,_,out⟩ := D.mem_others.mp m
    have ne : z ≠ w := by rintro rfl; exact out hw
    refine mem_filter.mpr ⟨m,(D.total _ zs (D.domain f.2.1).2 ne).resolve_right ?_⟩
    intro wz
    have := D.prior_lt hw wz
    have := D.outsider_decrease o out tu.le f.1.le
    have := D.outsider_before e hx zy
    omega
  unfold depth at inv
  omega

theorem depth_agree (sub : U ⊆ s) (disj : Disjoint (D.home r) U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (lo : r ≤ g) (hi : g ≤ r+3) :
    D.rank t y = g ↔ D.depth r U t y + D.prior U t y = g := by
  let X := D.others r U
  have xs := D.others_sub r U
  have ys := sub hy
  have pos := D.prior_lt hx e.2.1
  have full {k : Nat} (lk : r ≤ k) (hk : k ≤ s.card) :
      (D.home r).card + D.front U k t + D.front X k t = k := by
    have dis : Disjoint (D.home r ∪ U) X := disjoint_sdiff_self_right
    rw [← D.home_low e.1.le lk,← D.front_union disj,← D.front_union dis]
    unfold X others
    rw [union_sdiff_of_subset (union_subset (D.home_sub r) sub),D.full _ hk]
  have yb := D.rank_bound ys t
  unfold depth
  rw [D.prior_eq sub ys,D.prior_eq xs ys]
  by_cases l : r ≤ D.rank t y
  · have h := full l yb.le
    unfold X at h
    rw [D.prior_eq sub ys] at pos
    omega
  · by_cases high : r ≤ s.card
    · have h := full le_rfl high
      have f := D.front_mono U t (show D.rank t y + 1 ≤ r by omega)
      rw [D.inc_front sub hy _ rfl] at f
      have := D.front_mono X t (show D.rank t y ≤ r by omega)
      unfold X at h this
      omega
    · have h : (D.home r).card + U.card + X.card = s.card := by
        have dis : Disjoint (D.home r ∪ U) X := disjoint_sdiff_self_right
        rw [← card_union_of_disjoint disj,← card_union_of_disjoint dis]
        exact congrArg Finset.card (union_sdiff_of_subset (union_subset (D.home_sub r) sub))
      have ux : D.front U (D.rank t y) t ≤ U.card := card_filter_le _ _
      have xx : D.front X (D.rank t y) t ≤ X.card := card_filter_le _ _
      unfold X at xx h
      omega

/-- The first l+1 free labels would all lie left of the active exchange
if its local index reached the l-th initial free threshold. -/
theorem depth_threshold (o : Outward D U) (sub : Z ⊆ D.others r U)
    (e : D.step t x y) (hy : y ∈ U) (hz : z ∈ Z)
    (small : D.depth r U t y < r+3)
    (sh : D.depth r U t y ≤ (D.home r).card + D.prior Z 0 z) :
    D.prior U t y < D.prior U 0 z := by
  by_contra! le
  have cnt : D.prior Z 0 z < D.prior (D.others r U) t y := by
    have left (p : α) (hp : p ∈ Z) (early : D.prior U 0 p ≤ D.prior U 0 z) :
        D.R t p y := by
      obtain ⟨ps,_,out⟩ := D.mem_others.mp (sub hp)
      have ne : p ≠ y := by rintro rfl; exact out hy
      refine (D.total _ ps (D.domain e.2.1).2 ne).resolve_right ?_
      intro yp
      have := D.prior_lt hy yp
      have := D.outsider_decrease o out (Nat.zero_le _) e.1.le
      omega
    apply card_lt_card
    constructor
    · intro p hp
      obtain ⟨m,q⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨sub m, left p m ?_⟩
      apply card_le_card
      intro w hw
      obtain ⟨u,l⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨u,D.trans l q⟩
    · intro h
      exact D.ne (mem_filter.mp (h (mem_filter.mpr ⟨sub hz,left z hz le_rfl⟩))).2 rfl
  unfold depth at small sh
  omega

/-- On all three band gates the corrected shift is the same function
of the monotone prefix count at the central cut. -/
theorem depth_band (sub : U ⊆ s) (disj : Disjoint (D.home r) U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (b : wide r (D.rank t y)) :
    D.depth r U t y + D.front U (r+2) t = r+2 := by
  have eq := (D.depth_agree sub disj e hx hy (by have := b.1;omega) b.2).mp rfl
  have g := (D.exchange e).1
  rw [D.prior_eq sub (sub hy)] at eq
  unfold wide at b
  have cases : D.rank t y = r+1 ∨ D.rank t y = r+2 ∨ D.rank t y = r+3 := by omega
  rcases cases with a|a|a
  · have := D.inc_front sub hy _ a
    rw [show r+1+1=r+2 by omega] at this
    rw [a] at eq
    omega
  · rw [a] at eq
    exact eq
  · have := D.inc_front sub hx (r+2) (t:=t) (by omega)
    rw [show r+2+1=r+3 by omega] at this
    rw [a] at eq
    omega

end Leg

namespace Scene
variable (P : Scene r A B C)
include P

theorem spare_threshold (e : A.step t x y) (hy : y ∈ B.home r)
    (hz : z ∈ spare r A B C)
    (sh : A.depth r (B.home r) t y ≤
      (A.home r).card + A.prior (spare r A B C) 0 z) :
    A.prior (B.home r) t y < A.prior (B.home r) 0 z := by
  have sub : spare r A B C ⊆ A.others r (B.home r) := by
    intro p m
    obtain ⟨ps,a,b,_⟩ := mem_spare.mp m
    exact A.mem_others.mpr ⟨ps,a,b⟩
  have := P.few
  have := P.cap
  have := A.prior_bound hz 0
  exact A.depth_threshold P.right sub e hy hz (by omega) sh

end Scene
end
end H30
