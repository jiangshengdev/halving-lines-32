module

public import Sharp.W11Mask

@[expose] public section

/-! The checked byte inequalities imply a suffix bound for any path,
irrespective of the proposed price generator. -/
namespace H30.Cert.W11
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {i j g k h t n a b u d p q r s y z x : Nat} {v w : List Nat}


structure Priced (h g x y : Nat) : Prop where
  start : startCheck h g x y = true
  inner : ∀ t, h < t → t < 10 → allAt h g x t = true

def pageCheck (h g x y : Nat) : Bool :=
  startCheck h g x y && (List.range 10).all fun t => decide (t ≤ h) || allAt h g x t

theorem checked (ok : pageCheck h g x y = true) : Priced h g x y := by
  have m := Bool.and_eq_true_iff.mp ok
  refine ⟨m.1,fun t lo hi => ?_⟩
  have b := List.all_eq_true.mp m.2 t (List.mem_range.mpr hi)
  exact (Bool.or_eq_true_iff.mp b).resolve_left (decide_eq_false (Nat.not_le.mpr lo) ▸ by decide)

namespace Priced
variable (H : Priced h g x y)
include H

theorem range : h ≤ 3 ∧ h+g < 11 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp H.start).1).1).1

theorem tidy (j) (hj : j < states h) : get (up (states h) x) j < 128 := by
  have eq := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp H.start).1).1).2
  rw [← eq]
  exact trim_small hj _

theorem skip (hr : r < states h) (seen : Bool) : Price.get y false r ≤ Price.get x seen r := by
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp H.start).1).2
  have active : lit (fill (states h) 128) r := by
    unfold lit
    rw [get_fill hr (by decide)]
    decide
  have lo : ∀ j, j < states h → get (down (states h) y) j < 128 := by
    intro j hj
    rw [get_down hj];have := unit_lt y j;omega
  have e := guards_sound ok (show r+0 < states h from hr) active lo (fun _ m => trim_small m _)
  rw [Nat.add_zero,get_down hr,get_trim hr] at e
  unfold Price.get
  simp only [Bool.toNat_false]
  omega

theorem chain (le : a ≤ b) (lt : b < h) (hs : (h+1)*p+(b+1) < states h) :
    unit x ((h+1)*p+(b+1)) ≤ unit x ((h+1)*p+a) := by
  have single (i : Nat) (hi : i ≤ b) : unit x ((h+1)*p+(i+1)) ≤ unit x ((h+1)*p+i) := by
    have active := border_lit (by omega : (h+1)*p+i < states h) (by omega)
    have ok := (Bool.and_eq_true_iff.mp H.start).2
    have hr : (h+1)*p+i+1 < states h := by omega
    have e := guards_sound ok hr active (fun _ m => trim_small m _) (fun _ m => trim_small m _)
    rwa [get_trim hr,get_trim (by omega),Nat.add_assoc] at e
  have move (j : Nat) (lb : a ≤ j) (ub : j ≤ b) : unit x ((h+1)*p+j) ≤ unit x ((h+1)*p+a) := by
    induction lb with
    | refl => exact le_rfl
    | step prev ih => exact le_trans (single _ (by omega)) (ih (by omega))
  exact le_trans (single b le_rfl) (move b le le_rfl)

theorem edge (bound : t < 10) (hr : r < states h) (hs : s < states h)
    (arc : Compressed h t r s) :
    unit x s + (if g+t = 11 then unit x s % 2 + 3 else 0) ≤ unit x r := by
  have lim := H.range
  cases arc with
  | hidden lt r => rw [ite_eq_right (by omega),Nat.add_zero]
  | border eq p a b le lt =>
    subst t
    rw [ite_eq_right (by omega),Nat.add_zero]
    exact H.chain le lt hs
  | inner ht p a u d sum sd =>
    have ok := List.all_eq_true.mp (H.inner t ht bound) u (List.mem_range.mpr (by omega))
    have active := stripeAt_lit hr (by omega) sum sd
    have e := guards_sound ok hs active (fun j hj => by
      split
      · exact H.tidy j hj
      · exact trim_small hj _) (fun _ m => trim_small m _)
    rw [get_trim hr] at e
    split
    next mark =>
      rw [ite_eq_left mark,get_up hs,Nat.add_assoc] at e
      exact e
    next plain =>
      rw [ite_eq_right plain,get_trim hs] at e
      exact e

end Priced
end H30.Cert.W11
