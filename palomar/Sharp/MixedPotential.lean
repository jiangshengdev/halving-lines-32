module

public import Sharp.Common
public import Sharp.MixedCounters

@[expose] public section

/-! A free label can be temporarily displaced to the left by another free label.
Adding its past rightward free/free crossings to the number of V predecessors
gives a monotone counter, whose range at scored steps is tightly controlled. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}


namespace Leg
variable (D : Leg s)

def credit (V Z : Finset α) (z : α) (t : Nat) :=
  D.prior V t z + D.passed Z t z

theorem prior_flipped (U : Finset α) (z : α) : D.rev.prior U 0 z = D.prior U D.len z :=
  congrArg Finset.card (filter_congr fun _ _ => D.rev_start)

theorem charged_interval (f : Nat → Nat) (z : α) (r lo hi : Nat)
    (up : ∀ {t j}, t ≤ j → j ≤ D.len → f t ≤ f j)
    (valid : lo ≤ hi)
    (moves : ∀ {t y}, D.step t z y → wide r (D.rank t y) →
      lo ≤ f t ∧ f t < hi ∧ f t < f (t+1)) :
    D.mass (fun x _ g => x=z ∧ wide r g) + lo ≤ hi := by
  let cap := fun i => min hi (max lo (f i))
  have hz : ∀ t, 0 ≤ t → t < D.len →
      cap t + D.atom (fun x _ g => x=z ∧ wide r g) t ≤ cap (t+1) + 0 := by
    intro t _ ht
    unfold cap
    by_cases e : ∃ x y, D.step t x y ∧ x=z ∧ wide r (D.rank t y)
    · rw [show D.atom (fun x _ g => x=z ∧ wide r g) t = 1 from hit_yes e]
      obtain ⟨_,y,p,rfl,b⟩ := e
      have := moves p b
      omega
    · rw [show D.atom (fun x _ g => x=z ∧ wide r g) t = 0 from hit_no e]
      have := up (show t ≤ t+1 by omega) ht
      omega
  have h := span.separate (h:=cap) (g:=fun _ => 0) (Nat.zero_le D.len) hz
  rw [span.zero (f:=fun _ => 0) (Nat.zero_le _) (fun _ _ _ => rfl)] at h
  unfold cap at h
  unfold mass
  omega

end Leg

namespace Scene
variable (P : Scene r A B C)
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

theorem credit_upper (hz : z ∈ spare r A B C) (ht : t ≤ A.len) (hi : A.rank t z < r+3) :
    A.credit (C.home r) (spare r A B C) z t <
      (r+3-(A.home r).card-A.prior (spare r A B C) A.len z) +
      A.passed (spare r A B C) A.len z := by
  have past := A.prior_passed (spare r A B C) z ht le_rfl
  have bound := P.balance (k:=r+3) (by omega) le_rfl ht
  have v : A.prior (C.home r) t z ≤ A.front (C.home r) (r+3) t := by
    rw [A.prior_eq (C.home_sub _) (mem_spare.mp hz).1]
    exact A.front_mono _ _ hi.le
  have sub : spare r A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have f := A.front_mono (spare r A B C) t hi
  rw [A.inc_front sub hz _ rfl,← A.prior_eq sub (mem_spare.mp hz).1] at f
  unfold Leg.credit
  omega

end Scene
end
end H30
