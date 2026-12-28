module

public import Sharp.Side

@[expose] public section

/-! A penalty d is paid exactly once, at the initial node. The check is
over all second-cap levels; the first two columns may depend on d, and
the later columns can share a single table. No estimate of support is
required by this proof. -/
namespace H30.Cert
open H28.Finite.Rank H30.Finite H30.Wing
variable {n k j i a b u h c d t r e z p q q' x base ceil : Nat}
variable {X Y v w : List Nat} {back st : Bool} {f g : Plane} {pay : Nat → Option Nat}


def Menu (back st : Bool) (k a x y u cost : Nat) (f : Plane) : Prop :=
  All (fun d => Paid back st k a [x,min y (u+d)] d cost f) (y-u)

theorem adjust {y : Nat} (h : Budget.within X [x,y] = true) (u : Nat) :
    let d := (X[1]?).getD 0 - u
    d ≤ y-u ∧ Budget.within X [x,min y (u+d)] = true := by
  cases X with
  | nil => simp [Budget.within] at h
  | cons z zs =>
    cases zs with
    | nil => simp [Budget.within] at h
    | cons w ws =>
      cases ws <;> simp [Budget.within] at h ⊢
      omega

theorem weighted_sound {y z' v' : Nat}
    (L : Menu false st k a x y u e f) (R : Menu true st k b z z' v' e f)
    (fit : 12-a ≤ k) (fit' : 12-b ≤ k) :
    Join.Weighted.Sound ⟨k,a,b,[x,y],[z,z'],u,v',e⟩ := by
  intro hs A B run pos le le' left right strict
  obtain ⟨i,hi⟩ := adjust le u
  obtain ⟨j,hj⟩ := adjust le' v'
  exact two_prices (All.at_le L i) (All.at_le R j) fit fit' run (pos.mono hi hj)
    left right (fun _ => strict)

end H30.Cert
