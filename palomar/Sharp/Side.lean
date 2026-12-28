module

public import Sharp.Meter
public import Sharp.WingLow
public import Sharp.JoinTerminal

@[expose] public section

/-! Soundness for ordinary and alternating wings. No bound on the number
of Asc steps is required. The common center price pays each step on both
sides, in opposite directions. -/
namespace H30.Cert
open H28.Finite.Rank H30.Finite H30.Wing
variable {n k j i a b u h c d t r e z p q q' x base ceil : Nat}
variable {X Y v w : List Nat} {back st : Bool} {f g : Plane} {pay : Nat → Option Nat}

abbrev Board := Nat → Nat → Plane

def modes (st : Bool) (c : Nat) : Nat := if st = true ∧ 0 < c then 2 else 0

def ordinary (j : Nat) : Option Nat := some (gain j)

local instance stepDec (s : Bool) (c j q q' : Nat) : Decidable (stepOK s c j q q') := by
  unfold stepOK
  split
  · split <;> exact inferInstance
  · exact inferInstance

def prize (st : Bool) (k a : Nat) (X : List Nat) (c q q' j : Nat) : Option Nat :=
  if c = 0 then ordinary j
  else if c+j < (X[12-a-c]?).getD k ∧ stepOK st c j q q' then some (gain j)
  else none

theorem prize_paid (cap : c = 0 ∨ c+j < (X[12-a-c]?).getD k)
    (ok : stepOK st c j q q') : prize st k a X c q q' j = some (gain j) := by
  unfold prize
  split
  · rfl
  · rename_i h; exact ite_eq_left ⟨cap.resolve_left h,ok⟩

def Moves (back st : Bool) (k a : Nat) (X : List Nat) (F : Board) : Prop :=
  All (fun c => All (fun q => All (fun q' =>
    Shift back (k-c) (F c q) (F c q') (prize st k a X c q q'))
    (modes st c)) (modes st c)) (12-a)

def Links (back st : Bool) (k a : Nat) (X : List Nat) (F : Board) : Prop :=
  All (fun c => All (fun q => All (fun d =>
    Insert back (k-(c+1)) (F (c+1) q) (F c 0) d)
    (reserve k a X - (c+1))) (if st then 1 else 0)) (12-a-1)

structure Checked (back st : Bool) (k a : Nat) (X : List Nat)
    (base ceil : Nat) (F : Board) : Prop where
  start : init back k (12-a) base ceil (F (12-a) 0) = true
  moves : Moves back st k a X F
  links : Links back st k a X F

theorem within_modes (h : Reach k a X st c v p q) : q ≤ modes st c := by
  have t := h.phase
  by_cases e : q = 0
  · omega
  · rw [modes,ite_eq_left (t.2 e)];exact t.1

theorem Checked.read {F : Board}
    (checks : Checked back st k a X base ceil F) (fit : 12-a ≤ k)
    (run : Reach k a X st c v p q) (lt : ∀ x ∈ v, x < k) (nd : v.Nodup) :
    Meter back k base ceil (F c q) v p := by
  induction run with
  | start => exact init_sound checks.start lt nd
  | @asc c v w p q q' j before step cap phase ih =>
    have u : ∀ x ∈ v, x < k := fun x m => lt x (step.perm.mem_iff.mp m)
    have next := before.asc step cap phase
    have check := (((All.at_le checks.moves before.cut_le).at_le (within_modes before)).at_le
      (within_modes next))
    have size := before.size fit
    exact (ih u (step.perm.nodup_iff.mpr nd)).advance step (by omega) u check (prize_paid cap phase)
  | @release c v p q x before digit close ih =>
    have cut := before.cut_le
    have mode := before.phase
    have h : q ≤ (if st then 1 else 0) := by
      by_cases hz : q = 0
      · omega
      · rw [ite_eq_left (mode.2 hz).1];omega
    have check := ((All.at_le checks.links (i:=c) (by omega)).at_le h).at_le digit
    have size := before.size fit
    exact (ih (fun y m => lt y (List.mem_cons_of_mem _ m)) (List.nodup_cons.mp nd).2).push
      (by omega) lt nd check

/-- The table started at 36-d has paid the cost d already. -/
def Paid (back st : Bool) (k a : Nat) (X : List Nat) (d cost : Nat) (f : Plane) : Prop :=
  ∃ F : Board, F 0 0 = f ∧ Checked back st k a X (36-d) (72+cost) F

theorem Paid.read (x : Paid back st k a X d e f)
    (fit : 12-a ≤ k) (run : Reach k a X st 0 v p 0) (perm : v.Perm (List.range k)) :
    Meter back k (36-d) (72+e) f v p := by
  obtain ⟨F,rfl,h⟩ := x
  exact h.read fit run (fun _ m => List.mem_range.mp (perm.mem_iff.mp m))
    (perm.nodup_iff.mpr List.nodup_range)

theorem complement_perm (perm : v.Perm (List.range k)) :
    (complement k v).Perm (List.range k) := by
  have h : (complement k v).Perm (complement k (List.range k)) :=
    perm.map (fun x => k-1-x)
  rw [complement_range] at h
  exact h.trans (List.reverse_perm _)

theorem two_prices {hs : List Hit}
    (L : Paid false st k a X i e f) (R : Paid true st k b Y j e f)
    (fit : 12-a ≤ k) (fit' : 12-b ≤ k)
    (run : Projection k a b none 0 hs) (pos : capOnBothSides a b X Y hs)
    (left : faceLow false hs = 0) (right : faceLow true hs = 0)
    (test : st = true → strictOnBothSides hs) :
    three hs ≤ e + i + j := by
  obtain ⟨v,p,q,perm,r,s,h⟩ := Wing.pair run pos left right fit fit' test
  have := (L.read fit r perm).meet (R.read fit' s (complement_perm perm)) perm
  omega

theorem box_sound (L : Paid false false k a X 0 e f) (R : Paid true false k b Y 0 e f)
    (fit : 12-a ≤ k) (fit' : 12-b ≤ k) :
    Budget.Box.Sound ⟨k,a,b,0,0,X,Y,e⟩ := by
  intro hs run pos left right
  exact two_prices L R fit fit' run pos left right (by simp)

end H30.Cert
