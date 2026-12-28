module

public import Sharp.Dense

@[expose] public section

/-! Exact random access to a packed potential. A short binary partition
allows the kernel to share slices when checking many sparse prefixes.
The identity below is independent of payload or query range. -/
namespace H30.Cert.Sparse
open H28.Finite.Bytes

def peek : Nat → Nat → Nat → Nat
  | 0, p, r => unit p r
  | l+1, p, r =>
    let d := 2^(l+14)
    if r < d then peek l (p &&& ((1 <<< (8*d))-1)) r
    else peek l (p >>> (8*d)) (r-d)

theorem peek_eq (l p r : Nat) : peek l p r = unit p r := by
  induction l generalizing p r with
  | zero => rfl
  | succ l ih =>
    rw [peek]
    dsimp only
    split
    next h =>
      rw [ih,unit,unit,Nat.shiftLeft_eq, Nat.one_mul,
        Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul]
      exact congrArg (· &&& 127) (get_mod p h)
    next h =>
      rw [ih,unit,unit,get_shr,Nat.sub_add_cancel (Nat.le_of_not_gt h)]

def lookupPrice (p : Price) (s : Bool) (r : Nat) : Nat :=
  (peek 8 p r + s.toNat) / 2

theorem lookup_eq (p : Price) (s : Bool) (r : Nat) :
    lookupPrice p s r = Price.get p s r := by rw [lookupPrice,peek_eq]; rfl

end H30.Cert.Sparse
