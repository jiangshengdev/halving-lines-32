module

public import Sharp.Side

@[expose] public section

/-! Add a fixed credit to the left starting price and to the overall
ceiling. It cancels before drawing the conclusion. This lets four separate
certificates reuse one table of 12! central prices. -/
namespace H30.Cert
open H28.Finite.Rank H30.Finite H30.Wing
variable {n k j i a b u h c d t r e z p q q' x base ceil : Nat}
variable {X Y v w : List Nat} {back st : Bool} {f g : Plane} {pay : Nat → Option Nat}


def Raised (k a : Nat) (X : List Nat) (t cost : Nat) (f : Plane) : Prop :=
  ∃ F : Board, F 0 0 = f ∧ Checked false false k a X (36+t) (72+cost) F

theorem raised_box
    (L : Raised k a X t e f) (R : Paid true false k b Y 0 e f)
    (fit : 12-a ≤ k) (fit' : 12-b ≤ k) (amount : e ≤ z+t) :
    Budget.Box.Sound ⟨k,a,b,0,0,X,Y,z⟩ := by
  intro hs path pos left right
  obtain ⟨v,p,q,perm,r,s,h⟩ :=
    Wing.pair (strict:=false) path pos left right fit fit' (by simp)
  obtain ⟨F,rfl,u⟩ := L
  have m := u.read fit r (fun _ hg => List.mem_range.mp (perm.mem_iff.mp hg))
    (perm.nodup_iff.mpr List.nodup_range)
  have := m.meet (R.read fit' s (complement_perm perm)) perm
  change three hs ≤ z
  omega

end H30.Cert
