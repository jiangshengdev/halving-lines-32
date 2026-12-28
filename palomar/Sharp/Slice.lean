module

public import Sharp.Panel

@[expose] public section

/-! Release a previously frozen digit. One slice has n! entries. Small
slices live inside a page, larger slices are aligned to page boundaries. -/
namespace H30.Cert
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {n k j i a b u h c d t r e z : Nat} {x y v w : List Nat}

variable {f g : Plane}

def Slice (n : Nat) (f : Plane) (a : Nat) (g : Plane) (b : Nat) : Prop :=
  ∀ r, r < fact n → rd f (fact n*a+r) ≤ rd g (fact n*b+r)

def comparePage (n : Nat) (f : Plane) (a : Nat) (g : Plane) (b i : Nat) : Bool :=
  if n < 10 then
    segment (fact n) (page f 0) (page g 0) (fact n*a) (fact n*b) 0
  else
    segment width (page f (blocks n*a+i)) (page g (blocks n*b+i)) 0 0 0

private theorem packed (small : n < 10) (digit : a ≤ n) (hr : r < fact n) :
    fact n*a+r < width := by
  have e : fact n * (a+1) ≤ fact (n+1) := by
    rw [fact]; exact Nat.mul_le_mul_left _ (Nat.succ_le_succ digit)
  rw [Nat.mul_add,Nat.mul_one] at e
  have l := sz (n+1)
  rw [size_lo (by omega)] at l
  omega

private theorem aligned (f : Plane) (a : Nat) (large : 10 ≤ n) (limit : n ≤ 11) (r : Nat) :
    rd f (fact n*a+r) = unit (page f (blocks n*a+r/width)) (r%width) := by
  have eq := length_eqn (n:=n) (by omega)
  rw [size_hi large,Nat.mul_comm] at eq
  have rr : fact n*a+r = width*(blocks n*a+r/width)+r%width := by
    rw [← eq,Nat.mul_add,← Nat.mul_assoc, Nat.add_assoc,Nat.div_add_mod]
  rw [rr]
  exact rd_eq _ _ (Nat.mod_lt _ (by decide))

theorem slice (limit : n ≤ 11) (ha : a ≤ n) (hb : b ≤ n)
    (ok : FromTo (comparePage n f a g b) 0 (blocks n)) : Slice n f a g b := by
  intro r hr
  have good := ok _ (Nat.zero_le _) (block_lt (by omega) hr)
  unfold comparePage at good
  split at good
  next small =>
    rw [rd_lo f (packed small ha hr),rd_lo g (packed small hb hr)]
    exact segment_sound good hr
  next big =>
    rw [aligned f _ (by omega) limit, aligned g _ (by omega) limit]
    simpa only [Nat.add_zero,Nat.zero_add] using
      segment_sound good (Nat.mod_lt r (by decide : 0 < width))

theorem Slice.first (h : Slice n f 0 g b) (hr : r < fact n) :
    rd f r ≤ rd g (fact n*b+r) := by simpa only [Nat.mul_zero,Nat.zero_add] using h r hr

theorem Slice.last (h : Slice n f a g 0) (hr : r < fact n) :
    rd f (fact n*a+r) ≤ rd g r := by simpa only [Nat.mul_zero,Nat.zero_add] using h r hr

end H30.Cert
