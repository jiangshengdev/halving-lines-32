module

-- Adapted from jiangshengdev/halving-lines-28 (4fa7f19), H28/GateSplit.lean by src/derive.py
public import H30.Teams

@[expose] public section

/-! Each gate at or above 12 is partitioned according to the moving groups.
At gate 12 an excursion by the spare label, if needed, is charged separately. -/
namespace H30
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {t k : Nat}

def band (g : Nat) := 13 ≤ g ∧ g ≤ 15

namespace Leg
variable (D : Leg s)
def inside (U : Finset α) (i : Nat) := D.internal U (fun g => g=i)
def tri (U : Finset α) := D.internal U band
def load := D.gate 13 + D.gate 14 + D.gate 15
def push (z : α) (i : Nat) := D.mass (fun x _ g => x=z ∧ g=i)

@[simp] theorem inside_rev (U : Finset α) (i : Nat) :
    D.rev.inside U i = D.inside U i := D.internal_rev _ _

@[simp] theorem tri_rev (U : Finset α) : D.rev.tri U = D.tri U := D.internal_rev _ _

@[simp] theorem load_rev : D.rev.load = D.load := by simp only [load,D.gate_rev]

theorem band_card (P : α → α → Prop) :
    D.mass (fun x y g => P x y ∧ band g) =
      D.mass (fun x y g => P x y ∧ g=13) + D.mass (fun x y g => P x y ∧ g=14) +
        D.mass (fun x y g => P x y ∧ g=15) := by
  unfold mass
  rw [← span.add (Nat.zero_le _),← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  by_cases h : ∃ x y, D.step t x y
  · obtain ⟨x,y,e⟩ := h
    simp only [D.atom_step e]
    by_cases p : P x y
    · simp only [p,true_and,band,hit]
      split <;> split <;> split <;> split <;> omega
    · simp [p,hit]
  · simp only [D.atom_idle h,Nat.add_zero]

theorem tri_eq (U : Finset α) : D.tri U =
    D.inside U 13 + D.inside U 14 + D.inside U 15 := by
  simpa only [tri,inside,internal,and_assoc] using D.band_card (fun x y => x ∈ U ∧ y ∈ U)

theorem push_band (z : α) : D.mass (fun x _ g => x=z ∧ band g) =
    D.push z 13 + D.push z 14 + D.push z 15 := D.band_card (fun x _ => x=z)

theorem crossing (lo : D.rank 0 x < k) (ht : t ≤ D.len) (hi : k ≤ D.rank t x) :
    ∃ j y, D.step j x y ∧ D.rank j y=k := by
  obtain ⟨n,hitn,min⟩ := firstHit (fun i => k ≤ D.rank i x) ⟨t,hi⟩
  have bound := min t hi
  cases n with
  | zero => omega
  | succ n =>
    have lt : D.rank n x < k := Nat.lt_of_not_ge fun h => by have := min n h;omega
    by_cases h : ∃ u v, D.step n u v
    · obtain ⟨u,v,e⟩ := h
      obtain ⟨a,b,c⟩ := D.exchange e
      change k ≤ D.rank (n+1) x at hitn
      by_cases xu : x=u
      · subst u; exact ⟨n,v,e,by omega⟩
      by_cases xv : x=v
      · subst v; omega
      have := D.unchanged e xu xv
      omega
    · have e := D.idle_rank (t:=n) (by omega) h x
      change k ≤ D.rank (n+1) x at hitn
      omega

end Leg

namespace Full
variable (P : Full A B C)
include P

theorem piece (lo : 12 ≤ k) (hi : k ≤ 15) :
    A.gate k = k - A.team.card + A.inside B.team k + A.inside C.team k := by
  rw [← P.exits lo hi]
  unfold Leg.gate Leg.count Leg.exits Leg.inside Leg.internal Leg.mass
  rw [← span.add (Nat.zero_le _),← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  unfold Leg.depart
  by_cases h : ∃ x y, A.step t x y
  · obtain ⟨x,y,e⟩ := h
    simp only [A.atom_step e]
    by_cases g : A.rank t y = k
    · have off := (A.team_away e (lo.trans g.ge)).1
      rcases P.sides (A.domain e.2.1).1 off with xu|xv
      · have no := P.toPacked.u_not_v xu
        by_cases yu : y ∈ B.team <;> simp [xu,no,yu,g,hit]
      · have no := P.toPacked.v_not_u xv
        have yv := P.toChain.from_left e xv
        simp [xv,no,yv,g,hit]
    · simp [g,hit]
  · simp only [A.atom_idle h,Nat.add_zero]

theorem three : A.load = 3*(14-A.team.card) + A.tri B.team + A.tri C.team := by
  have := P.toPacked.cap
  unfold Leg.load
  rw [A.tri_eq,A.tri_eq,P.piece (k:=13) (by decide) (by decide),
    P.piece (k:=14) (by decide) (by decide),P.piece (k:=15) (by decide) (by decide)]
  omega

theorem small : 12 - A.team.card + A.inside B.team 12 + A.inside C.team 12 = A.gate 12 :=
  (P.piece le_rfl (by decide)).symm

theorem small_total :
    A.inside B.team 12 + A.inside C.team 12 + B.inside C.team 12 + B.inside A.team 12 +
    C.inside A.team 12 + C.inside B.team 12 ≤ 0 := by
  have := P.small
  have := P.rot.small
  have := P.rot.rot.small
  have := P.total
  have := P.low
  omega

theorem middle_total :
    A.inside B.team 14 + A.inside C.team 14 + B.inside C.team 14 + B.inside A.team 14 +
    C.inside A.team 14 + C.inside B.team 14 = 54 := by
  have := P.piece (k:=14) (by decide) (by decide)
  have := P.rot.piece (k:=14) (by decide) (by decide)
  have := P.rot.rot.piece (k:=14) (by decide) (by decide)
  have := P.toPacked.cap
  have := P.rot.toPacked.cap
  have := P.rot.rot.toPacked.cap
  have := P.total
  have := P.middle
  omega

theorem tri_total :
    90 ≤ A.tri B.team + A.tri C.team + B.tri C.team + B.tri A.team + C.tri A.team + C.tri B.team := by
  have a := P.three
  have b := P.rot.three
  have c := P.rot.rot.three
  unfold Leg.load at a b c
  have := P.toPacked.cap
  have := P.rot.toPacked.cap
  have := P.rot.rot.toPacked.cap
  have := P.total
  have := P.many
  omega

end Full
end
end H30
