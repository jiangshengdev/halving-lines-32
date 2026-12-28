module

public import Sharp.W11Step

@[expose] public section

/-! Periodic byte masks for the scaled Lehmer moves. The shift at
the last retained digit is one byte; longer moves factor through it. -/
namespace H30.Cert.W11
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {i j g k h t n a b u d p q r s y z x : Nat} {v w : List Nat}


def runs (n u : Nat) := n/u + if n%u = 0 then 0 else 1

def stripeAt (h t u : Nat) :=
  let floor := (fill (block h t) 128) <<< (8*(block h t*u))
  let row := repeatBits (slab h t) floor 40 (t-u)
  repeatBits (cycle h t) row 40 (runs (states h) (cycle h t))

def borderMask (h : Nat) :=
  repeatBits (h+1) (fill h 128) 40 (runs (states h) (h+1))

def startCheck (h g x y : Nat) : Bool :=
  let n := states h
  decide (h ≤ 3 ∧ h+g < 11) &&
  trim n (up n x) == up n x &&
  guards n 0 (fill n 128) (down n y) (trim n x) &&
  guards n 1 (borderMask h) (trim n x) (trim n x)

def check (h g x t u : Nat) : Bool :=
  let n := states h
  let y := if g+t=11 then up n x else trim n x
  guards n (delta h t u) (stripeAt h t u) y (trim n x)

def allAt (h g x t : Nat) : Bool := (List.range t).all (check h g x t)

theorem runs_small : runs (states h) u < 2^40 := by
  have m : states h ≤ 3628800 := Nat.div_le_self (fact 10) (fact h)
  have := Nat.div_le_self (states h) u
  unfold runs
  split <;> omega

theorem runs_lt (pos : 0 < u) (valid : u*p+r < n) : p < runs n u := by
  have h : p ≤ n/u :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm];omega)
  unfold runs
  split
  · rename_i e
    have f := Nat.div_add_mod n u
    rw [e,Nat.add_zero] at f
    exact (Nat.lt_of_mul_lt_mul_left (show u*p < u*(n/u) by omega))
  · omega

theorem border_lit (valid : (h+1)*p+a < states h) (ha : a < h) :
    lit (borderMask h) ((h+1)*p+a) := by
  have hi : lit (fill h 128) a := by
    unfold lit
    rw [get_fill ha (by decide)]
    decide
  exact repeatBits_lit hi runs_small (runs_lt (Nat.succ_pos _) valid)

theorem stripeAt_lit (valid : cycle h t*p+(slab h t*a+(block h t*u+d)) < states h)
    (bound : t < 11) (sum : a+u < t) (sd : d < block h t) :
    lit (stripeAt h t u) (cycle h t*p+(slab h t*a+(block h t*u+d))) := by
  have hi : lit (fill (block h t) 128) d := by
    unfold lit
    rw [get_fill sd (by decide)]
    decide
  have row := repeatBits_lit (p:=slab h t) (f:=40) (n:=t-u) (j:=a)
    (lit_shl (d:=block h t*u) hi) (by omega) (by omega)
  have pos : 0 < cycle h t :=
    Nat.mul_pos (Nat.mul_pos (by omega : 0 < block h t) (by omega)) (by omega)
  exact repeatBits_lit row runs_small (runs_lt pos valid)

end H30.Cert.W11
