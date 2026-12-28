module
public import H32.Cuts26
@[expose] public section

/-! Mixed steps at the varying height. We may credit one extra outward
step for every gate-14 run, even if that run is empty. The extra phase
index distinguishes cell visits between successive switches. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {X Y Z : Plan26}
variable {t u g i j : Nat}

namespace Leg
variable (D : Leg s) (U : Finset α) (F : Plan26)
def mix26 (t : Nat) := D.depart U (F.height t) t
def mixed26 := span 0 D.len (D.mix26 U F)
def own26 (t : Nat) := D.atom (fun x y g => x ∈ U ∧ y ∈ U ∧ g=F.height t) t
def inner26 := span 0 D.len (D.own26 U F)
def credit26 (t : Nat) := 13 + F.plus (F.f t) -
  ((D.home 11).card + D.front U (F.height t) t)
def tick26 (t : Nat) := D.credit26 U F t + F.f t
end Leg

namespace Task26
variable (P : Task26 A B C X Y Z)
include P

theorem pair_sum26 (lo : 11 ≤ g) (hi : g ≤ 15) (ht : t ≤ A.len) :
    (A.home 11).card + A.front (B.home 11) g t + A.front (C.home 11) g t = g := by
  have a := P.balance lo hi ht
  rw [card_eq_zero.mp P.empty] at a
  simpa only [Leg.front,filter_empty,card_empty,Nat.add_zero] using a

theorem conflict26 (lo : 13 ≤ g) (hi : g ≤ 14)
    (u : A.cell (B.home 11) g i) (v : A.cell (C.home 11) g j) :
    (A.home 11).card+i+j ≠ g := by
  obtain ⟨t,ht,_,ut,ut'⟩ := A.cell_front (B.home_sub _) u
  obtain ⟨n,hn,_,vn,vn'⟩ := A.cell_front (C.home_sub _) v
  rcases le_total t n with le|le
  · have := Outward.monotone P.right (g-1) le hn
    have := P.pair_sum26 (g:=g-1) (by omega) (by omega) hn
    omega
  · have := Outward.monotone P.right (g+1) le ht
    have := P.pair_sum26 (g:=g+1) (by omega) (by omega) hn
    omega

theorem split26 :
    A.score26 X = A.mixed26 (B.home 11) X +
      A.inner26 (B.home 11) X + A.inner26 (C.home 11) X := by
  unfold Leg.score26 Leg.mixed26 Leg.inner26 Leg.mix26 Leg.own26 Leg.depart
  rw [← span.add (Nat.zero_le _),← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  by_cases h : ∃ x y, A.step t x y
  · obtain ⟨x,y,e⟩ := h
    simp only [A.atom_step e]
    by_cases gate : A.rank t y=X.height t
    · have dom := (A.domain e.2.1).1
      have free := P.empty
      have notfree : x ∉ spare 11 A B C := by simp [card_eq_zero.mp free]
      have away := A.home_away e (r:=11) (by have := X.range t;omega)
      by_cases b : x ∈ B.home 11
      · have c := disjoint_left.mp P.rot.disj b
        by_cases d : y ∈ B.home 11 <;> simp [gate,b,c,d,hit]
      · have c : x ∈ C.home 11 := by
          by_contra no
          exact notfree (mem_spare.mpr ⟨dom,away.1,b,no⟩)
        have d := P.from_left e c
        simp [gate,b,c,d,hit]
    · simp [gate,hit]
  · simp only [A.atom_idle h,Nat.add_zero]

theorem credit26_eq (ht : t ≤ A.len) :
    A.credit26 (B.home 11) X t + (A.home 11).card + A.front (B.home 11) (X.height t) t =
      13 + X.plus (X.f t) := by
  have := X.range t
  have := P.pair_sum26 (g:=X.height t) (by omega) (by omega) ht
  have := X.base t
  unfold Leg.credit26
  omega

theorem credit26_value (ht : t ≤ A.len) :
    A.credit26 (B.home 11) X t + (A.home 11).card ≤ 13 + X.pos := by
  have := P.credit26_eq ht
  have := X.limit t
  omega

theorem credit26_step (ht : t < A.len) :
    A.credit26 (B.home 11) X t + A.mix26 (B.home 11) X t ≤ A.credit26 (B.home 11) X (t+1) := by
  have a := P.credit26_eq ht.le
  have b := P.credit26_eq (t:=t+1) ht
  have f := Outward.flow P.right (X.height t) ht
  have := X.range t
  have := X.range (t+1)
  have := X.gain t (t+1) (by omega)
  have := X.mono (Nat.le_succ t)
  have up : X.plus (X.f t) ≤ X.plus (X.f (t+1)) := by
    have := X.mono (show t ≤ t+1 by omega)
    unfold Plan26.plus;omega
  unfold Leg.mix26
  rcases le_total (X.height (t+1)) (X.height t) with go|go
  · have := A.front_mono (B.home 11) (t+1) go
    omega
  · have := A.front_mono (C.home 11) (t+1) go
    have := P.pair_sum26 (g:=X.height t) (t:=t+1) (by omega) (by omega) ht
    have := P.pair_sum26 (g:=X.height (t+1)) (t:=t+1) (by omega) (by omega) ht
    omega

theorem credit26_span (lo : t ≤ u) (hi : u ≤ A.len) :
    A.credit26 (B.home 11) X t + span t u (A.mix26 (B.home 11) X) ≤ A.credit26 (B.home 11) X u := by
  induction u,lo using Nat.le_induction with
  | base => rw [span.same,Nat.add_zero]
  | succ j tj ih =>
    rw [span.succ tj]
    have := ih (by omega)
    have := P.credit26_step (t:=j) hi
    omega

theorem mixed26_limit : A.mixed26 (B.home 11) X + (A.home 11).card ≤ 13 + X.pos := by
  have := P.credit26_value (t:=A.len) le_rfl
  have := P.credit26_span (Nat.zero_le A.len) le_rfl
  unfold Leg.mixed26
  omega

theorem tick26_limit (ht : t ≤ A.len) :
    A.tick26 (B.home 11) X t + (A.home 11).card ≤ 13 + X.pos + X.r := by
  have := P.credit26_value ht
  have := X.cap t
  unfold Leg.tick26
  omega

theorem tick26_eq (ht : t ≤ A.len) (hu : u ≤ A.len)
    (eq : A.tick26 (B.home 11) X t = A.tick26 (B.home 11) X u) :
    X.f t = X.f u ∧ X.height t=X.height u ∧
    A.front (B.home 11) (X.height t) t = A.front (B.home 11) (X.height u) u ∧
    A.front (C.home 11) (X.height t) t = A.front (C.home 11) (X.height u) u := by
  unfold Leg.tick26 at eq
  have same : X.f t = X.f u := by
    rcases le_total t u with h|h
    · have := P.credit26_span h hu
      have := X.mono h
      omega
    · have := P.credit26_span h ht
      have := X.mono h
      omega
  have height : X.height t=X.height u := by simp only [Plan26.height,same]
  have := X.range t
  have := X.range u
  have i := P.credit26_eq ht
  rw [same] at i
  have := P.credit26_eq hu
  have := P.pair_sum26 (g:=X.height t) (by omega) (by omega) ht
  have := P.pair_sum26 (g:=X.height u) (by omega) (by omega) hu
  omega

end Task26
end
end H30
