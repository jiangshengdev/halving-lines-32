module

public import Sharp.Slice
public import Sharp.WingSize

@[expose] public section

/-! Price the two wings in opposite directions. The right table is indexed
by the ranks of complemented values, so that its upper bound and the left
lower requirement use the identical center table. -/
namespace H30.Cert
open H28.Finite.Rank H30.Finite H30.Wing
variable {n k j i a b u h c d t r e z p q q' x base ceil : Nat}
variable {X Y v w : List Nat} {back st : Bool} {f g : Plane} {pay : Nat → Option Nat}


def Meter (back : Bool) (k base ceil : Nat) (f : Plane) (v : List Nat) (p : Nat) : Prop :=
  if back then rd f (rank (complement k v)) + p + base ≤ ceil
  else p + base ≤ rd f (rank v)

def Shift (back : Bool) (n : Nat) (f g : Plane) (pay : Nat → Option Nat) : Prop :=
  if back then Offers n g f pay else Offers n f g pay

def Insert (back : Bool) (n : Nat) (f g : Plane) (d : Nat) : Prop :=
  if back then Slice n g (n-d) f 0 else Slice n f 0 g d

theorem Meter.advance (m : Meter back k base ceil f v p)
    (step : Asc v j w) (len : v.length = n)
    (lt : ∀ x ∈ v, x < k)
    (offer : Shift back n f g pay) (ok : pay j = some e) :
    Meter back k base ceil g w (p+e) := by
  cases back <;> simp only [Meter,Shift,ite_true,Bool.false_eq_true,ite_false] at *
  · have := offer len step ok
    omega
  · have l : (complement k w).length = n := by
      rw [complement,List.length_map,← step.perm.length_eq,len]
    have := offer l (step.complement_swap lt) ok
    omega

theorem Meter.push (m : Meter back k base ceil f v p) (len : v.length = n)
    (lt : ∀ y ∈ x::v, y < k) (nd : (x::v).Nodup)
    (check : Insert back n f g (less x v)) :
    Meter back k base ceil g (x::v) p := by
  subst n
  cases back <;> simp only [Meter,Insert,ite_true,Bool.false_eq_true,ite_false] at *
  · rw [rank]
    exact m.trans (check.first (rank_lt _))
  · have l : (complement k v).length = v.length := List.length_map _
    have digit := less_complement (lt x List.mem_cons_self) (List.nodup_cons.mp nd).1
      (fun z h => lt z (List.mem_cons_of_mem _ h))
    have hr := rank_lt (complement k v)
    rw [l] at hr
    change rd _ (rank ((k-1-x)::complement k v)) + p + base ≤ ceil
    rw [rank,l,show less (k-1-x) (complement k v) = v.length - less x v by omega]
    exact (Nat.add_le_add_right (Nat.add_le_add_right (check.last hr) p) base).trans m

theorem complement_invol (lt : ∀ x ∈ v, x < k) :
    complement k (complement k v) = v := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    change (k-1-(k-1-x)) :: complement k (complement k v) = x::v
    rw [ih (fun y m => lt y (List.mem_cons_of_mem _ m))]
    have := lt x List.mem_cons_self
    rw [show k-1-(k-1-x) = x by omega]

theorem Meter.meet {b' : Nat} (left : Meter false k base ceil f v p)
    (right : Meter true k b' ceil f (complement k v) q)
    (perm : v.Perm (List.range k)) : p+q+base+b' ≤ ceil := by
  have lt : ∀ x ∈ v, x < k := fun _ m => List.mem_range.mp (perm.mem_iff.mp m)
  simp only [Meter,ite_true,Bool.false_eq_true,ite_false,complement_invol lt] at left right
  omega

/-- Finite closed interval checks written as conjunctions. -/
def All (P : Nat → Prop) : Nat → Prop
  | 0 => P 0
  | n+1 => All P n ∧ P (n+1)

theorem All.at_le {P : Nat → Prop} (h : All P n) (b : i ≤ n) : P i := by
  induction n with
  | zero => rw [show i = 0 by omega]; exact h
  | succ n ih =>
    by_cases e : i = n+1
    · rw [e];exact h.2
    · exact ih h.1 (by omega)

def init (back : Bool) (k cut base ceil : Nat) (f : Plane) : Bool :=
  if back then decide (rd f (fact (k-cut)-1) + base ≤ ceil)
  else decide (base ≤ rd f 0)

theorem init_sound (check : init back k c base ceil f = true)
    (lt : ∀ x ∈ (List.range k).drop c, x < k) (nd : ((List.range k).drop c).Nodup) :
    Meter back k base ceil f ((List.range k).drop c) 0 := by
  have h := rank_complement nd lt
  rw [rank_start,Nat.add_zero,List.length_drop,List.length_range] at h
  cases back <;> simpa only [Meter,init,ite_true,Bool.false_eq_true,ite_false,h,rank_start,
    Nat.add_zero,Nat.zero_add,decide_eq_true_eq] using check

end H30.Cert
