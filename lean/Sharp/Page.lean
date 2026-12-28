module

public import Sharp.Guard

@[expose] public section

/-! The largest full rank vector would need 12! bytes. Pages hold 10!
successive ranks, with separate proofs for boundary swaps. -/
namespace H30.Cert
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {n k j i a b u h c d t r e z : Nat} {x y v w : List Nat}


abbrev width : Nat := 3628800
abbrev subWidth : Nat := 362880
abbrev Plane := List Nat

def page (p : Plane) (i : Nat) := (p[i]?).getD 0
def rd (p : Plane) (r : Nat) := unit (page p (r/width)) (r%width)
def size (n : Nat) := fact (min n 10)
def blocks (n : Nat) := if n ≤ 10 then 1 else if n = 11 then 11 else 132

theorem sz (n : Nat) : size n ≤ width := by
  have h : min n 10 ≤ 10 := Nat.min_le_right _ _
  exact (by decide +kernel : ∀ a : Fin 11, fact a.val ≤ width) ⟨_,Nat.lt_succ_of_le h⟩

theorem size_lo (h : n ≤ 10) : size n = fact n := by
  rw [size,Nat.min_eq_left h]

theorem size_hi (h : 10 ≤ n) : size n = width := by
  rw [size,Nat.min_eq_right h]; rfl

theorem length_eqn (h : n ≤ 12) : blocks n * size n = fact n := by
  exact (by decide +kernel : ∀ m : Fin 13, blocks m.val * size m.val = fact m.val) ⟨n,Nat.lt_succ_of_le h⟩

theorem block_lt (h : n ≤ 12) (hr : r < fact n) : r / width < blocks n := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < width)]
  exact lt_of_lt_of_le (hr.trans_eq (length_eqn h).symm) (Nat.mul_le_mul_left _ (sz n))

theorem rd_eq (f : Plane) (i : Nat) (hr : r < width) :
    rd f (width*i+r) = unit (page f i) r := by
  rw [rd,Nat.mul_add_div (by decide : 0 < width),Nat.div_eq_of_lt hr,Nat.add_zero,
    Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]

theorem rd_lo (f : Plane) (hr : r < width) :
    rd f r = unit (page f 0) r := by
  simpa only [Nat.mul_zero,Nat.zero_add] using rd_eq f 0 hr

/-- Add a small score without carries. The equality in clean is checked
independently, so potentials remain arbitrary natural numbers. -/
def inc (n x g : Nat) := if g=0 then trim n x else trim n x + fill n g

def clean (n x g : Nat) : Bool :=
  if g=0 then true else decide (g < 128) && (trim n (inc n x g) == inc n x g)

theorem clean_get {X : Nat} (ok : clean n X e = true) (hr : r < n) :
    get (inc n X e) r = unit X r + e ∧ get (inc n X e) r < 128 := by
  unfold clean at ok
  split at ok
  next eq =>
    rw [inc,ite_eq_left eq,get_trim hr,eq,Nat.add_zero]
    exact ⟨rfl,unit_lt ..⟩
  next ne =>
    have a := Bool.and_eq_true_iff.mp ok
    have b := of_decide_eq_true a.1
    constructor
    · rw [inc,ite_eq_right ne,get_sum hr (fun i hi => by
        rw [get_trim hi,get_fill hi (by omega)];have := unit_lt X i;omega),
        get_trim hr,get_fill hr (by omega)]
    · rw [← eq_of_beq a.2];exact trim_small hr _

def checkInc (n mask src dst g : Nat) : Bool :=
  clean n src g && guards n 0 mask (inc n src g) (trim n dst)

theorem inc_sound {X Y mask : Nat} (ok : checkInc n mask X Y e = true)
    (hr : r < n) (act : lit mask r) : unit X r + e ≤ unit Y r := by
  obtain ⟨small,h⟩ := Bool.and_eq_true_iff.mp ok
  have u := guards_sound h (show r+0<n from hr) act
    (fun _ hi => (clean_get small hi).2) (fun i hi => trim_small hi _)
  rwa [Nat.add_zero,(clean_get small hr).1,get_trim hr] at u

def segment (n X Y a b g : Nat) : Bool :=
  checkInc n (fill n 128) (X >>> (8*a)) (Y >>> (8*b)) g

theorem unit_shr (X d r : Nat) : unit (X >>> (8*d)) r = unit X (r+d) := by
  rw [unit,get_shr];rfl

theorem segment_sound {X Y : Nat} (ok : segment n X Y a b e = true) (hr : r < n) :
    unit X (a+r) + e ≤ unit Y (b+r) := by
  unfold segment at ok
  have active : lit (fill n 128) r := by
    unfold lit;rw [get_fill hr (by decide)];decide
  have z := inc_sound ok hr active
  rwa [unit_shr,unit_shr,Nat.add_comm r a,Nat.add_comm r b] at z

def smallMove (n t X Y g : Nat) : Bool :=
  (List.range t).all fun u =>
    checkInc n (stripe n t u) X (Y >>> (8*jump t u)) g

theorem small_sound {X Y : Nat} (ok : smallMove (size k) t X Y e = true)
    (len : v.length = min k 10) (swap : Asc v i w) (et : t = v.length-i) :
    unit X (rank v) + e ≤ unit Y (rank w) := by
  subst t
  have hr := rank_lt v
  obtain ⟨src,hu,_,mv⟩ := move (oldAsc swap) (rfl : v.length = v.length)
  have s : size k = fact v.length := by rw [size,← len]
  have bound := sz k
  have tiny : v.length - i < 2^40 := by have := Nat.min_le_right k 10;omega
  have mark := stripe_lit (n:=size k) (by unfold width at bound;omega) tiny
    (s.symm ▸ hr : rank v < size k) src
  have a := List.all_eq_true.mp ok _ (List.mem_range.mpr hu)
  have h := inc_sound a (s.symm ▸ hr : rank v < size k) mark
  rwa [unit_shr,← mv] at h

end H30.Cert
