module

public import Sharp.FastBits

@[expose] public section

/-! One guarded high-bit test compares all the selected lanes. -/
namespace H30.Cert
open H28.Finite.Bytes H28.Finite.Rank

def guards (n d mask x y : Nat) : Bool :=
  ((y + fill n 1 + ((x ^^^ fill n 127) >>> (8*d))) &&& mask) == mask

theorem get_xor (a b r : Nat) : get (a ^^^ b) r = get a r ^^^ get b r := by
  rw [get_eq,get_eq,get_eq]
  change ((a ^^^ b) / (2^8)^r % 2^8) = (a / (2^8)^r % 2^8) ^^^ (b / (2^8)^r % 2^8)
  rw [← Nat.pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

private theorem inv7 {x : Nat} (h : x < 128) : x ^^^ 127 = 127-x :=
  (by decide +kernel : ∀ z : Fin 128, z.val ^^^ 127 = 127-z.val) ⟨x,h⟩

theorem guards_sound {n d mask x y r : Nat} (ok : guards n d mask x y = true)
    (hr : r+d < n) (src : lit mask r)
    (hx : ∀ j, j < n → get x j < 128) (hy : ∀ j, j < n → get y j < 128) :
    get x (r+d) ≤ get y r := by
  have e : (y + fill n 1 + ((x ^^^ fill n 127) >>> (8*d))) &&& mask = mask := eq_of_beq ok
  have l : lit ((y + fill n 1 + ((x ^^^ fill n 127) >>> (8*d))) &&& mask) r := by
    rw [e];exact src
  unfold lit at l
  rw [get_and,Nat.testBit_and] at l
  have high := (Bool.and_eq_true_iff.mp l).1
  have lo (i) (hi : i < n) : get (y + fill n 1) i = get y i + 1 := by
    rw [get_sum hi (fun j hj => by rw [get_fill hj (by decide)];have := hy j hj;omega),
      get_fill hi (by decide)]
  have hi (i) (b : i+d < n) :
      get ((x ^^^ fill n 127) >>> (8*d)) i = 127-get x (i+d) := by
    rw [get_shr,get_xor,get_fill b (by decide),inv7 (hx _ b)]
  rw [get_sum (show r < r+1 by omega) (fun i h => by
    rw [lo i (by omega),hi i (by omega)];have := hy i (by omega);omega),
    lo r (by omega),hi r hr] at high
  by_contra h
  have b : get y r + 1 + (127-get x (r+d)) < 2^7 := by have := hx _ hr;omega
  exact Bool.noConfusion (high.symm.trans (Nat.testBit_lt_two_pow b))

end H30.Cert
