module

public import Sharp.MixedCounters

@[expose] public section

/-! Every pair appears once across the three legs. In particular the free/free
allowance is an equality, including exchanges away from the four gates. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

private theorem sums_swap (X Y : Finset α) (f : α → α → Nat) :
    (∑ x ∈ X, ∑ y ∈ Y, f x y) = ∑ y ∈ Y, ∑ x ∈ X, f x y := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x X hx ih =>
    simp only [sum_insert hx,sum_add_distrib,ih]

namespace Leg
variable (D : Leg s)

/-- Exchanges inside Z on an entire leg. -/
def zz (Z : Finset α) := ∑ x ∈ Z, D.passed Z D.len x

theorem zz_internal (Z : Finset α) : D.zz Z = D.internal Z (fun _ => True) := by
  unfold zz internal
  rw [← D.sum_by_push Z (fun _ y _ => y ∈ Z ∧ True)]
  refine sum_congr rfl fun x _ => ?_
  rw [D.mass_card]
  apply card_nbij' (fun y => (x,y)) Prod.snd
  · intro y hy
    obtain ⟨h,a⟩ := mem_filter.mp hy
    obtain ⟨m,b⟩ := mem_filter.mp h
    obtain ⟨t,_,_,e⟩ := D.change (Nat.zero_le _) le_rfl b a
    exact D.mem_edges.mpr ⟨t,e,rfl,m,trivial⟩
  · rintro ⟨u,v⟩ hv
    obtain ⟨t,e,h,m,_⟩ := D.mem_edges.mp hv
    change u = x at h
    subst u
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,D.before e (Nat.zero_le _)⟩,D.after e e.1 le_rfl⟩
  · exact fun _ _ => rfl
  · intro p hp
    obtain ⟨_,_,e,_⟩ := D.mem_edges.mp hp
    exact Prod.ext e.symm rfl

def flipCount (x y : α) := hit (D.start x y ∧ D.finish y x)

theorem flipped_once (x y : α) : D.flipCount x y + D.flipCount y x ≤ hit (D.meets x y) := by
  unfold flipCount
  by_cases h : D.start x y ∧ D.finish y x
  · rw [hit_yes h,hit_no (show ¬(D.start y x ∧ D.finish x y) from fun k => D.asymm h.1 k.1)]
    rw [hit_yes (D.meets_of_change (Nat.zero_le _) le_rfl h.1 h.2)]
  · rw [hit_no h,Nat.zero_add]
    refine hit_mono fun g => ?_
    obtain ⟨t,_,_,e⟩ := D.change (Nat.zero_le _) le_rfl g.1 g.2
    exact ⟨t,.inr e⟩

theorem zz_sum (Z : Finset α) :
    (∑ x ∈ Z, ∑ y ∈ Z, (D.flipCount x y + D.flipCount y x)) = D.zz Z + D.zz Z := by
  unfold zz
  simp only [sum_add_distrib,D.passed_sum,flipCount]
  exact congrArg (fun n => (∑ x ∈ Z, ∑ y ∈ Z, hit (D.start x y ∧ D.finish y x)) + n)
    (sums_swap Z Z (fun y x => hit (D.start x y ∧ D.finish y x)))

theorem prior_total (Z : Finset α) (sub : Z ⊆ s) :
    (∑ x ∈ Z, ∑ y ∈ Z, hit (D.start y x)) = Lengths.pairs Z.card := by
  simpa only [sum_hit,prior,start,Nat.sub_zero] using D.prior_sum sub 0
end Leg

namespace Chain
variable (K : Chain A B C)
include K

theorem flip_once (hx : x ∈ s) (hy : y ∈ s) :
    A.flipCount x y + A.flipCount y x + (B.flipCount x y + B.flipCount y x) +
      (C.flipCount x y + C.flipCount y x) = hit (A.start x y) + hit (A.start y x) := by
  have hi := (Nat.add_le_add (Nat.add_le_add (A.flipped_once x y) (B.flipped_once x y))
    (C.flipped_once x y)).trans (K.once x y)
  by_cases ne : x = y
  · subst y
    have an : ¬A.start x x := fun h => A.ne h rfl
    have bn : ¬B.start x x := fun h => B.ne h rfl
    have cn : ¬C.start x x := fun h => C.ne h rfl
    simp only [Leg.flipCount,an,bn,cn,false_and,hit_no not_false,Nat.add_zero]
  have pos : 0 < A.flipCount x y + A.flipCount y x + (B.flipCount x y + B.flipCount y x) +
      (C.flipCount x y + C.flipCount y x) := by
    have af : ∀ u v, A.flipCount u v = hit (A.start u v ∧ B.start u v) :=
      fun u v => hit_ext (and_congr_right' (K.ab v u))
    have bf : ∀ u v, B.flipCount u v = hit (B.start u v ∧ C.start u v) :=
      fun u v => hit_ext (and_congr_right' (K.bc v u))
    have cf : ∀ u v, C.flipCount u v = hit (C.start u v ∧ A.start u v) :=
      fun u v => hit_ext (and_congr_right' (K.ca v u))
    have addpos (p q : Nat) : 0 < p+q ↔ 0 < p ∨ 0 < q := by omega
    simp only [af,bf,cf,addpos,hit_pos]
    rcases A.total 0 hx hy ne with a|a <;> rcases B.total 0 hx hy ne with b|b <;>
      rcases C.total 0 hx hy ne with c|c <;> unfold Leg.start <;> tauto
  rcases A.total 0 hx hy ne with h|h
  · rw [hit_yes h,hit_no (A.asymm h)];omega
  · rw [hit_yes h,hit_no (A.asymm h)];omega

theorem zz_total {Z : Finset α} (sub : Z ⊆ s) :
    A.zz Z + B.zz Z + C.zz Z = Lengths.pairs Z.card := by
  have h : (∑ x ∈ Z, ∑ y ∈ Z, (A.flipCount x y + A.flipCount y x +
      (B.flipCount x y + B.flipCount y x) + (C.flipCount x y + C.flipCount y x))) =
      ∑ x ∈ Z, ∑ y ∈ Z, (hit (A.start x y) + hit (A.start y x)) :=
    sum_congr rfl fun _ m => sum_congr rfl fun _ n => K.flip_once (sub m) (sub n)
  have a := A.zz_sum Z
  have b := B.zz_sum Z
  have c := C.zz_sum Z
  have u := A.prior_total Z sub
  have v : (∑ x ∈ Z, ∑ y ∈ Z, hit (A.start x y)) = Lengths.pairs Z.card :=
    (sums_swap Z Z (fun x y => hit (A.start x y))).trans u
  simp only [sum_add_distrib] at a b c h
  omega
end Chain
end
end H30
