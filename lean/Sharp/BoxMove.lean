module

public import Sharp.Page
public import Sharp.JoinTerminal
public import Sharp.AlignBand

@[expose] public section

/-! Suffix potentials for the small rectangles. Each byte of a potential
is indexed by a Lehmer rank. It bounds the possible reward of the remaining
walk with either zero or one low exchange still available. -/
namespace H30.Cert
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {k a b e f ban price i j g r p q u v : Nat}
variable {X Y : List Nat} {cs : List Col} {hs : List Hit} {c : Col}


/-- One transition in reverse Bellman order.  The potential after the swap
is shifted down to the source indices before the guarded comparison. -/
def boxMove (k i p q g : Nat) : Bool :=
  let n := fact k
  let t := k-i
  clean n q g && (List.range t).all fun j =>
    guards n (jump t j) (stripe n t j) (inc n q g) (trim n p)

theorem boxMove_sound {x y : List Nat} (ok : boxMove k i p q g = true)
    (lim : k ≤ 10) (swap : Asc x i y) (len : x.length = k) :
    unit q (rank y) + g ≤ unit p (rank x) := by
  have hr : rank x < fact k := len ▸ rank_lt x
  have hw : rank y < fact k := by rw [← len,swap.perm.length_eq];exact rank_lt y
  obtain ⟨src,hj,_,mv⟩ := move (oldAsc swap) len
  obtain ⟨small,all⟩ := Bool.and_eq_true_iff.mp ok
  have row := List.all_eq_true.mp all _ (List.mem_range.mpr hj)
  have bound : fact k < 2^40-1 := by
    have n := sz k
    rw [size_lo lim] at n
    unfold width at n
    omega
  have marked := stripe_lit bound (by omega : k-i < 2^40) hr src
  have z := guards_sound row (mv ▸ hw : rank x + jump (k-i) (gap (k-i) (rank x)) < fact k)
    marked (fun _ h => (clean_get small h).2) (fun _ h => trim_small h _)
  rwa [← mv,(clean_get small hw).1,get_trim hr] at z

def boxLeave (k p q : Nat) : Bool := p == q || checkInc (fact k) (fill (fact k) 128) q p 0

theorem boxLeave_sound (ok : boxLeave k p q = true) (hr : r < fact k) :
    unit q r ≤ unit p r := by
  rcases Bool.or_eq_true_iff.mp ok with eq|check
  · exact (congrArg (fun n => unit n r) (eq_of_beq eq).symm).le
  · have active : lit (fill (fact k) 128) r := by
      unfold lit;rw [get_fill hr (by decide)];decide
    exact inc_sound check hr active

/-- At a low hit go from column price u to p. Other hits keep the budget.
Identical cold and hot vectors need only one check. -/
def boxTest (k shift : Nat) (positions : List Nat) (p u q v : Nat) : Bool :=
  boxLeave k p q && boxLeave k u v &&
  positions.all fun i =>
    if shift+i = 12 then boxMove k i u p 0
    else
      let g := (decide (13 ≤ shift+i ∧ shift+i ≤ 15)).toNat
      boxMove k i p p g && (p == u || boxMove k i u u g)

def takePrice (p u e : Nat) := if e = 0 then p else u

theorem boxTest_leave {positions : List Nat} (ok : boxTest k g positions p u q v = true)
    (hr : r < fact k) (e : Nat) :
    unit (takePrice q v e) r ≤ unit (takePrice p u e) r := by
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  unfold takePrice
  split
  · exact boxLeave_sound x hr
  · exact boxLeave_sound y hr

theorem boxTest_low {positions : List Nat} {x y : List Nat} (ok : boxTest k g positions p u q v = true)
    (lim : k ≤ 10) (swap : Asc x i y) (len : x.length = k)
    (leg : i ∈ positions) (low : g+i=12) : unit p (rank y) ≤ unit u (rank x) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i leg
  rw [ite_eq_left low] at h
  exact boxMove_sound h lim swap len

theorem boxTest_other {positions : List Nat} {x y : List Nat}
    (ok : boxTest k g positions p u q v = true)
    (lim : k ≤ 10) (swap : Asc x i y) (len : x.length = k)
    (leg : i ∈ positions) (ne : g+i≠12) (e : Nat) :
    unit (takePrice p u e) (rank y) + (decide (13 ≤ g+i ∧ g+i ≤ 15)).toNat ≤
      unit (takePrice p u e) (rank x) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i leg
  rw [ite_eq_right ne] at h
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp h
  unfold takePrice
  split
  · exact boxMove_sound first lim swap len
  · rcases Bool.or_eq_true_iff.mp last with eq|yes
    · rw [← eq_of_beq eq]
      exact boxMove_sound first lim swap len
    · exact boxMove_sound yes lim swap len

end H30.Cert
