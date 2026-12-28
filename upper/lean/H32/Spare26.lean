module
public import H32.Quad26
public import H32.Row78
@[expose] public section

/-! Width-four charge inequality for the second trim. Each initially
unassigned label is charged at the two ends of the same arc. The only
numerical hypothesis in this stage is the bound on the number of such
labels. Adapted from Sharp.MixedPotential and the first-trim budget. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

namespace Leg
variable (D : Leg s)

def quadVolume (r : Nat) := D.gate (r+1)+D.gate (r+2)+D.gate (r+3)+D.gate (r+4)

theorem quad_interval (f : Nat → Nat) (z : α) (r lo hi : Nat)
    (up : ∀ {t j}, t ≤ j → j ≤ D.len → f t ≤ f j)
    (valid : lo ≤ hi)
    (moves : ∀ {t y}, D.step t z y → quad r (D.rank t y) →
      lo ≤ f t ∧ f t < hi ∧ f t < f (t+1)) :
    D.mass (fun x _ g => x=z ∧ quad r g) + lo ≤ hi := by
  let cap := fun i => min hi (max lo (f i))
  have hz : ∀ t, 0 ≤ t → t < D.len →
      cap t + D.atom (fun x _ g => x=z ∧ quad r g) t ≤ cap (t+1) + 0 := by
    intro t _ ht
    unfold cap
    by_cases e : ∃ x y, D.step t x y ∧ x=z ∧ quad r (D.rank t y)
    · rw [show D.atom (fun x _ g => x=z ∧ quad r g) t = 1 from hit_yes e]
      obtain ⟨_,y,p,rfl,b⟩ := e
      have := moves p b
      omega
    · rw [show D.atom (fun x _ g => x=z ∧ quad r g) t = 0 from hit_no e]
      have := up (show t ≤ t+1 by omega) ht
      omega
  have h := span.separate (h:=cap) (g:=fun _ => 0) (Nat.zero_le D.len) hz
  rw [span.zero (f:=fun _ => 0) (Nat.zero_le _) (fun _ _ _ => rfl)] at h
  unfold cap at h
  unfold mass
  omega


end Leg

def cost26 (A B C : Leg s) (r : Nat) :=
  A.charge (B.home r) (spare r A B C) (r+4-(A.home r).card) +
  C.rev.charge (B.home r) (spare r A B C) (r+4-(C.home r).card)

namespace Layer26
/- Adapted from Sharp.MixedPotential. -/
section
variable (P : Layer26 r A B C)
include P

theorem grows (hz : z ∉ C.home r) (tj : t ≤ j) (hi : j ≤ A.len)
    (m : y ∈ C.home r) (pre : A.R t y z) : A.R j y z := by
  refine (A.total j (A.domain pre).1 (A.domain pre).2 (A.ne pre)).resolve_right ?_
  intro h
  obtain ⟨_,_,_,e⟩ := A.change tj hi pre h
  exact hz (P.from_left e m)

theorem credit_mono (hz : z ∈ spare r A B C) (tj : t ≤ j) (hi : j ≤ A.len) :
    A.credit (C.home r) (spare r A B C) z t ≤ A.credit (C.home r) (spare r A B C) z j :=
  Nat.add_le_add (A.prior_lift fun _ m => P.grows (mem_spare.mp hz).2.2.2 tj hi m)
    (A.passed_mono _ _ tj hi)

theorem credit_strict (hz : z ∈ spare r A B C) (e : A.step t z y) (lo : r ≤ A.rank t y) :
    A.credit (C.home r) (spare r A B C) z t <
      A.credit (C.home r) (spare r A B C) z (t+1) := by
  have mono : ∀ v ∈ C.home r, A.R t v z → A.R (t+1) v z :=
    fun _ m => P.grows (mem_spare.mp hz).2.2.2 (Nat.le_succ _) e.1 m
  by_cases m : y ∈ C.home r
  · exact Nat.add_lt_add_of_lt_of_le (A.prior_raise mono e m)
      (A.passed_mono _ _ (Nat.le_succ t) e.1)
  · have hy : y ∈ spare r A B C :=
      mem_spare.mpr ⟨(A.domain e.2.1).2,(A.home_away e lo).2,
        fun v => (mem_spare.mp hz).2.2.1 (P.right e v),m⟩
    exact Nat.add_lt_add_of_le_of_lt (A.prior_lift mono) (A.passed_strict e hy)

theorem credit_lower (hz : z ∈ spare r A B C) (ht : t ≤ A.len) (lo : r ≤ A.rank t z) :
    r - (A.home r).card - A.prior (spare r A B C) 0 z - A.prior (B.home r) 0 z ≤
      A.credit (C.home r) (spare r A B C) z t := by
  have past := A.prior_passed (spare r A B C) z (Nat.zero_le t) ht
  have down : A.prior (B.home r) t z ≤ A.prior (B.home r) 0 z :=
    A.prior_lift fun _ m => Outward.precedes P.right m (mem_spare.mp hz).2.2.1 (Nat.zero_le _) ht
  have high (U : Finset α) (su : U ⊆ s) : A.front U r t ≤ A.prior U t z := by
    rw [A.prior_eq su (mem_spare.mp hz).1]
    exact A.front_mono U _ lo
  have := high (B.home r) (B.home_sub _)
  have := high (C.home r) (C.home_sub _)
  have := high (spare r A B C) (fun _ m => (mem_spare.mp m).1)
  have := P.balance (k:=r) le_rfl (by omega) ht
  unfold Leg.credit
  omega

theorem credit_upper (hz : z ∈ spare r A B C) (ht : t ≤ A.len) (hi : A.rank t z < r+4) :
    A.credit (C.home r) (spare r A B C) z t <
      (r+4-(A.home r).card-A.prior (spare r A B C) A.len z) +
      A.passed (spare r A B C) A.len z := by
  have past := A.prior_passed (spare r A B C) z ht le_rfl
  have bound := P.balance (k:=r+4) (by omega) le_rfl ht
  have v : A.prior (C.home r) t z ≤ A.front (C.home r) (r+4) t := by
    rw [A.prior_eq (C.home_sub _) (mem_spare.mp hz).1]
    exact A.front_mono _ _ hi.le
  have sub : spare r A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have f := A.front_mono (spare r A B C) t hi
  rw [A.inc_front sub hz _ rfl,← A.prior_eq sub (mem_spare.mp hz).1] at f
  unfold Leg.credit
  omega
end

/- Adapted from Sharp.MixedFree. -/
section
variable (P : Layer26 r A B C)
include P

theorem free_interval (few : (spare r A B C).card ≤ 1) (hz : z ∈ spare r A B C) :
    A.mass (fun x _ g => x=z ∧ quad r g) +
      (r - (A.home r).card - A.prior (spare r A B C) 0 z - A.prior (B.home r) 0 z) ≤
    min (A.rev.prior (C.home r) 0 z) (r+4-(A.home r).card-A.rev.prior (spare r A B C) 0 z)
      + A.passed (spare r A B C) A.len z := by
  rw [A.prior_flipped,A.prior_flipped]
  apply A.quad_interval (A.credit (C.home r) (spare r A B C) z) z r _ _ (P.credit_mono hz)
  · obtain ⟨t,ht,lo⟩ := A.leaves (mem_spare.mp hz).1 (mem_spare.mp hz).2.1
    have h := (P.credit_lower hz ht lo).trans (P.credit_mono hz ht le_rfl)
    have := A.prior_bound hz A.len
    have := few
    unfold Leg.credit at h
    omega
  · intro t y e g
    unfold quad at g
    have near := (A.exchange e).1
    have h := P.credit_mono hz (show t+1 ≤ A.len from e.1) le_rfl
    have up := P.credit_upper hz e.1.le (by omega)
    have strict := P.credit_strict hz e (by omega)
    refine ⟨P.credit_lower hz e.1.le (by omega),?_,strict⟩
    unfold Leg.credit at h strict up ⊢
    omega

theorem free_initial (hz : z ∈ spare r A B C) (lo : r ≤ k) (hi : k ≤ r+4) :
    k ≤ (A.home r).card + A.prior (spare r A B C) 0 z + A.prior (B.home r) 0 z ∨
      hit (A.rank 0 z < k) = 1 := by
  by_cases q : A.rank 0 z < k
  · exact .inr (hit_yes q)
  left
  have b := P.balance lo hi (Nat.zero_le _)
  rw [A.all_high (fun _ m => hi.trans (P.first m))] at b
  have v : k ≤ A.rank 0 z := Nat.le_of_not_lt q
  have i := A.front_mono (spare r A B C) 0 v
  have x := A.front_mono (B.home r) 0 v
  rw [A.prior_eq (B.home_sub _) (mem_spare.mp hz).1,
    A.prior_eq (show spare r A B C ⊆ s from fun _ m => (mem_spare.mp m).1) (mem_spare.mp hz).1]
  omega

theorem free_charge (few : (spare r A B C).card ≤ 1) (hz : z ∈ spare r A B C) :
    A.push z (r+1) + A.push z (r+2) + A.push z (r+3) + A.push z (r+4) + (r+4-(A.home r).card) ≤
      hit (A.rank 0 z < r+1) + hit (A.rank 0 z < r+2) + hit (A.rank 0 z < r+3) + hit (A.rank 0 z < r+4) +
      A.prior (spare r A B C) 0 z +
      min (A.prior (B.home r) 0 z) (r+4-(A.home r).card-A.prior (spare r A B C) 0 z) +
      min (A.rev.prior (C.home r) 0 z) (r+4-(A.home r).card-A.rev.prior (spare r A B C) 0 z) +
      A.passed (spare r A B C) A.len z := by
  have h := P.free_interval few hz
  rw [A.quad_card r (fun x _ => x=z)] at h
  have := P.free_initial hz (k:=r+1) (by omega) (by omega)
  have := P.free_initial hz (k:=r+2) (by omega) (by omega)
  have := P.free_initial hz (k:=r+3) (by omega) (by omega)
  have := P.free_initial hz (k:=r+4) (by omega) (by omega)
  unfold Leg.push
  omega

theorem free_total (few : (spare r A B C).card ≤ 1) :
    (∑ z ∈ spare r A B C, A.push z (r+1)) + (∑ z ∈ spare r A B C, A.push z (r+2)) +
    (∑ z ∈ spare r A B C, A.push z (r+3)) + (∑ z ∈ spare r A B C, A.push z (r+4)) +
      (spare r A B C).card * (r+4-(A.home r).card) ≤
      A.front (spare r A B C) (r+1) 0 + A.front (spare r A B C) (r+2) 0 +
      A.front (spare r A B C) (r+3) 0 + A.front (spare r A B C) (r+4) 0 + Lengths.pairs (spare r A B C).card +
      A.charge (B.home r) (spare r A B C) (r+4-(A.home r).card) +
      A.rev.charge (C.home r) (spare r A B C) (r+4-(A.home r).card) +
      A.zz (spare r A B C) := by
  have sub : spare r A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have ranks : (∑ z ∈ spare r A B C, A.prior (spare r A B C) 0 z) =
      Lengths.pairs (spare r A B C).card := by
    simpa only [Nat.sub_zero] using A.prior_sum sub 0
  have h := Rows.sum_mono (U:=spare r A B C) (fun _ m => P.free_charge few m)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,ranks] at h
  simp only [Leg.charge,Leg.zz,Leg.front_sum]
  exact h
end

/- Adapted from Sharp.Mixed. -/
section
variable (P : Layer26 r A B C)
include P

theorem mixed_arc (few : (spare r A B C).card ≤ 1) :
    A.quadVolume r + (spare r A B C).card * (r+4-(A.home r).card) ≤
      A.quadArea (B.home r) r + A.quadArea (C.home r) r +
      (4*(r-(A.home r).card)+10) + Lengths.pairs (spare r A B C).card +
      A.charge (B.home r) (spare r A B C) (r+4-(A.home r).card) +
      A.rev.charge (C.home r) (spare r A B C) (r+4-(A.home r).card) +
      A.zz (spare r A B C) := by
  have := P.cap
  have := P.drop (k:=r+1) (by omega) (by omega)
  have := P.drop (k:=r+2) (by omega) (by omega)
  have := P.drop (k:=r+3) (by omega) (by omega)
  have := P.drop (k:=r+4) (by omega) (by omega)
  have := P.free_total few
  unfold Leg.quadVolume
  rw [A.quadArea_eq,A.quadArea_eq,P.split_gate (by omega),P.split_gate (by omega),P.split_gate (by omega),P.split_gate (by omega)]
  omega

end

theorem mixed_one26 (P : Layer26 11 A B C) (one : (spare 11 A B C).card = 1) :
    fourVol A B C 11 ≤
      (internal26 A B C 11 + cost26 A B C 11) +
      (internal26 B C A 11 + cost26 B C A 11) +
      (internal26 C A B 11 + cost26 C A B 11) + 42 := by
  have sub : spare 11 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have zz := P.toChain.zz_total sub
  have := P.cap
  have := P.rot.cap
  have := P.rot.rot.cap
  have := P.population
  have a := P.mixed_arc one.le
  have b := P.rot.mixed_arc (by rw [spare_rot];exact one.le)
  have c := P.rot.rot.mixed_arc (by rw [spare_rot,spare_rot];exact one.le)
  unfold internal26 cost26
  rw [spare_rot 11 B C A,spare_rot 11 A B C] at c ⊢
  rw [spare_rot 11 A B C] at b
  simp only [one,Nat.one_mul,Lengths.pairs,Nat.reduceSub,Nat.reduceDiv,
    Leg.quadVolume] at a b c zz
  unfold fourVol total3
  omega

end Layer26
end
end H30
