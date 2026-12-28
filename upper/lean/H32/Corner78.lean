module
public import H32.Group78
@[expose] public section

/-! An empty group at three free labels. The first face of either full
group would have to attain the entire free charge. Its last free label
then has at most one group predecessor, excluding internal centers.
The gap on that leg cannot be six. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

namespace Leg
variable (D : Leg s)
theorem bonus_small78 (d S : Nat) (sz : Z.card ≤ d) (le : d ≤ S) :
    D.rowBonus U Z d S = 0 := by
  unfold rowBonus
  apply sum_eq_zero
  intro j _
  have := card_filter_le Z (fun z => j < D.prior U 0 z)
  omega

theorem bonus_room78 (d S : Nat) (sz : U.card ≤ S) :
    D.rowBonus U Z d S = 0 := by
  unfold rowBonus
  apply sum_eq_zero
  intro j hj
  have := mem_range.mp hj
  omega

theorem strict_charge78 (d : Nat) (hz : z ∈ Z) (drop : d - D.prior Z 0 z < D.prior U 0 z) :
    D.charge U Z d + 1 ≤ ∑ x ∈ Z, D.prior U 0 x := by
  have h : (∑ x ∈ Z, (min (D.prior U 0 x) (d-D.prior Z 0 x) + hit (x=z))) ≤
      ∑ x ∈ Z, D.prior U 0 x := by
    apply Rows.sum_mono
    intro x _
    by_cases e : x=z
    · rw [hit_yes e,e]; omega
    · rw [hit_no e]; omega
  rw [sum_add_distrib,sum_hit] at h
  have pos : 0 < (Z.filter fun x => x=z).card := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  unfold charge
  omega

end Leg

namespace Frame78
variable (P : Frame78 13 A B C)
include P

/-- Equality in the row estimate prevents truncation of the first charge
if the background is full and the other row threshold is at least k. -/
theorem cap_sum78 (a : (A.home 13).card = 13)
    (l : C.inside (B.home 13) 13 = 0)
    (w : Lengths.pairs (B.home 13).card + (B.home 13).card * (spare 13 A B C).card ≤
      win78 A B C + Lengths.pairs ((B.home 13).card-3))
    (hz : z ∈ spare 13 A B C) :
    A.prior (B.home 13) 0 z ≤ 3-A.prior (spare 13 A B C) 0 z := by
  let Z := spare 13 A B C
  let U := B.home 13
  have sub : Z ⊆ s := fun _ h => (mem_spare.mp h).1
  have low := P.usage
  unfold used innerLow at low
  have t := P.rot.cap
  have h := P.row_bound (S:=3) (T:=16) (by omega) (by omega) (by omega)
  rw [a,A.bonus_small78 3 3 P.few (by decide),C.rev.bonus_room78 _ 16 (by omega),
    Nat.add_zero] at h
  have high := show win78 A B C ≤ earned 13 A B C from min_le_left _ _
  unfold earned at high
  rw [a] at high
  let d := 16-(C.home 13).card
  have eq : (∑ y ∈ Z, A.prior U 0 y) + (∑ y ∈ Z, C.rev.prior U 0 y) = U.card*Z.card := by
    have ct : (∑ _ ∈ Z, U.card) = U.card*Z.card := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
    rw [← sum_add_distrib,← ct]
    refine sum_congr rfl fun y hy => ?_
    have e := P.ca.opp_priors (B.home_sub 13) (sub hy)
    rw [hit_no (mem_spare.mp hy).2.2.1,Nat.add_zero] at e
    exact (Nat.add_comm _ _).trans e
  have right : C.rev.charge U Z d ≤ ∑ y ∈ Z, C.rev.prior U 0 y :=
    Rows.sum_mono fun _ _ => min_le_left _ _
  by_contra! lose
  have gap := A.strict_charge78 (Z:=Z) (U:=U) 3 hz lose
  simp only [Nat.reduceAdd,Nat.reduceSub] at high
  unfold Z U at gap right eq
  unfold d at right
  omega

theorem corner78 (m : (spare 13 A B C).card = 3)
    (a : (A.home 13).card = 13) (b : (B.home 13).card = 13) (c : (C.home 13).card = 0) :
    False := by
  have low := P.usage
  unfold used innerLow at low
  have central : 72 ≤ win78 A B C := by
    have h := P.need78
    have v := P.rot.win_row78
    have q := P.rot.rot.win_row78
    rw [spare_rot 13 A B C,m,a,b,c,
      show B.inside (C.home 13) 13=0 by omega,show A.inside (C.home 13) 13=0 by omega] at v
    rw [spare_rot 13 B C A,spare_rot 13 A B C,m,a,b,c,
      show C.inside (A.home 13) 13=0 by omega,show B.inside (A.home 13) 13=0 by omega] at q
    change win78 B C A ≤ 0 at v
    change win78 C A B ≤ 72 at q
    unfold Budget78.Case.need record78 at h
    dsimp only at h
    rw [m] at h
    change 144 ≤ _ at h
    omega
  have sub : spare 13 A B C ⊆ s := fun _ h => (mem_spare.mp h).1
  obtain ⟨z,hz,i⟩ := A.vector_index (j:=2) sub (by omega)
  have cnt := P.cap_sum78 a (by omega) (by
    rw [b,m]; change 78+13*3 ≤ win78 A B C + 45; omega) hz
  have no : A.inside (B.home 13) 15 = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨t,x,y,e,hx,hy,g⟩ := A.mass_pos.mp pos
    have left := A.prior_lt hx (A.before e (Nat.le_refl t))
    have value := (A.depth_agree (B.home_sub 13) P.disj e hx hy (g:=15) (by decide) (by decide)).mp g
    have := P.spare_threshold e hy hz (by omega)
    omega
  have empty := card_eq_zero.mp c
  have gone : A.inside (C.home 13) 15 = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨_,x,_,_,hx,_⟩ := A.mass_pos.mp pos
    rw [empty] at hx
    exact notMem_empty _ hx
  have moves : (∑ z ∈ spare 13 A B C, A.push z 15) ≤ A.zz (spare 13 A B C) := by
    unfold Leg.push
    rw [A.sum_by_push (spare 13 A B C) (fun _ _ g => g=15),A.zz_internal]
    apply A.mass_mono
    rintro t x y e ⟨hx,he⟩
    exact ⟨hx,mem_spare.mpr ⟨(A.domain e.2.1).2,(A.home_away e (by omega : 13 ≤ A.rank t y)).2,
      fun hy => (mem_spare.mp hx).2.2.1 (P.right e hy),by rw [empty]; simp⟩,trivial⟩
  have zz := P.toChain.zz_total sub
  rw [m] at zz
  have eq := P.drop (k:=15) (by decide) (by decide)
  have high := P.high.1.1
  rw [P.split_gate (k:=15) (by decide)] at high
  change _ = 3 at zz
  omega

theorem nonempty78 : 0 < (A.home 13).card := by
  have p := P.population
  have x := P.rot.cap
  have y := P.rot.rot.cap
  have z := P.few
  by_contra! h
  exact P.rot.corner78 (by rw [spare_rot]; omega) (by omega) (by omega) (by omega)

end Frame78
end
end H30
