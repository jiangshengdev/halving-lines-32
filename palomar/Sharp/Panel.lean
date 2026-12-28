module

public import Sharp.Address

@[expose] public section

/-! A checker page compares all outgoing moves of all ranks in the page,
including moves that land on other pages. -/
namespace H30.Cert
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {n k j i a b u h c d t r e z : Nat} {x y v w : List Nat}


def cross (k t b e : Nat) (f g : Plane) : Bool :=
  if t < 10 then smallMove (size k) t (page f b) (page g b) e
  else if t=10 then
    let a := b%11
    (List.range 10).all fun i =>
      decide (i<a) || segment subWidth (page f b) (page g (11*(b/11)+(i+1)))
        (subWidth*i) (subWidth*a) e
  else
    let a := b/11
    let i := b%11
    decide (i<a) || segment width (page f b) (page g (11*(i+1)+a)) 0 0 e

def inspect (k : Nat) (f g : Plane) (pay : Nat → Option Nat) (p : Nat) : Bool :=
  (List.range k).all fun t =>
    match pay (k-t) with
    | none => true
    | some e => cross k t p e f g

def FromTo (check : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → check i = true

theorem FromTo.one {check : Nat → Bool} {i : Nat} (ok : check i = true) :
    FromTo check i (i+1) := by
  intro j a b
  rwa [show j=i by omega]

theorem FromTo.merge {check : Nat → Bool} {i j k : Nat}
    (p : FromTo check i j) (q : FromTo check j k) : FromTo check i k :=
  fun n s t => if e : n < j then p n s e else q n (Nat.le_of_not_gt e) t

theorem FromTo.check {check : Nat → Bool} {lo hi : Nat}
    (ok : (List.range' lo (hi-lo)).all check = true) : FromTo check lo hi := by
  intro i a b
  exact List.all_eq_true.mp ok _ (List.mem_range'.mpr ⟨i-lo,by omega,by simp;omega⟩)

theorem edge_covered {f g : Plane} {u : Nat}
    (h : Address k t r u) (checks : ∀ b, b < blocks k → cross k t b e f g = true) :
    rd f r + e ≤ rd g u := by
  cases h with
  | @inner p v w j dom step len t et ht =>
    have ok := checks p dom
    rw [cross,ite_eq_left ht] at ok
    have hr : rank v < width := (rank_lt v).trans_le (by rw [len]; exact sz k)
    have hw : rank w < width := (rank_lt w).trans_le (by rw [← step.perm.length_eq,len];exact sz k)
    rw [rd_eq f p hr,rd_eq g p hw]
    exact small_sound ok len step et
  | next p a b d dom le hb hd =>
    have ha : a < 11 := by omega
    have m : (11*p+a)%11 = a := by omega
    have q : (11*p+a)/11 = p := by omega
    have ok := checks _ dom
    simp only [cross,lt_self_iff_false,ite_false,ite_true,m,q] at ok
    have piece := List.all_eq_true.mp ok b (List.mem_range.mpr hb)
    have good := (Bool.or_eq_true_iff.mp piece).resolve_left (by simp [Nat.not_lt.mpr le])
    have ab : subWidth*b+d < width := by unfold subWidth width at *;omega
    have aa : subWidth*a+d < width := by unfold subWidth width at *;omega
    rw [rd_eq f _ ab,rd_eq g _ aa]
    exact segment_sound good hd
  | first a b d dom le hb hd =>
    have m : (11*a+b)%11 = b := by omega
    have q : (11*a+b)/11 = a := by omega
    have ok := checks _ dom
    simp only [cross,show ¬ (11 < 10) by decide,show ¬(11=10) by decide,ite_false,m,q] at ok
    have good := (Bool.or_eq_true_iff.mp ok).resolve_left (by simp [Nat.not_lt.mpr le])
    rw [rd_eq f _ hd,rd_eq g _ hd]
    simpa only [Nat.zero_add] using segment_sound good hd

def Offers (k : Nat) (f g : Plane) (pay : Nat → Option Nat) : Prop :=
  ∀ {v w : List Nat} {i e : Nat}, v.length = k → Asc v i w →
    pay i = some e → rd f (rank v) + e ≤ rd g (rank w)

theorem offers {f g : Plane} {pay : Nat → Option Nat} (bound : k ≤ 12)
    (ok : FromTo (inspect k f g pay) 0 (blocks k)) : Offers k f g pay := by
  intro v w i e len step paid
  have b := step.range
  refine edge_covered (addr step len bound) ?_
  intro p dom
  have eq := List.all_eq_true.mp (ok p (Nat.zero_le _) dom) (k-i) (List.mem_range.mpr (by omega))
  simpa only [show k-(k-i)=i by omega, paid] using eq

end H30.Cert
