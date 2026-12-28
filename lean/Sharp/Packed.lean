module

public import H28.Finite.Rank
public import Sharp.DryModel

@[expose] public section

/-! A single byte represents two adjacent bounds. Its high bit is reserved
for independent comparisons, and the low bit stores the increment from
entering the column with an already occupied central gate. -/
namespace H30.Cert
open H28.Finite.Bytes H28.Finite.Rank H30.Finite

theorem oldAsc {v w i} (h : Asc v i w) : H28.Finite.Asc v i w := by
  cases h
  exact .mk _ _ (by assumption)

abbrev Price := Nat
def unit (p r : Nat) := get p r &&& 127
def Price.get (p : Price) (seen : Bool) (r : Nat) := (unit p r + seen.toNat) / 2
def trim (n p : Nat) := p &&& fill n 127

theorem unit_lt (p r : Nat) : unit p r < 128 :=
  Nat.lt_succ_of_le Nat.and_le_right
theorem get_trim {n r : Nat} (h : r < n) (p : Nat) :
    get (trim n p) r = unit p r := by
  rw [trim,get_and,get_fill h (by decide)]; rfl

theorem trim_small {n r : Nat} (h : r < n) (p : Nat) : get (trim n p) r < 128 := by
  rw [get_trim h]; exact unit_lt _ _

theorem get_sum {n x y r : Nat} (h : r < n)
    (sm : ∀ i, i < n → get x i + get y i < 256) :
    get (x+y) r = get x r + get y r := by
  rw [get_add (fun i hi => sm i (hi.trans h)),Nat.mod_eq_of_lt (sm r h)]

/-- A bytewise comparison with a mask of active source ranks. -/
def leAt (n active x y : Nat) : Bool :=
  let a := x &&& active
  let b := y &&& active
  a + trim n (b-a) == b

theorem leAt_sound {n active x y r} (ok : leAt n active x y = true)
    (hr : r < n) (ha : get active r = 255)
    (hx : ∀ i, i < n → get x i < 128) : get x r ≤ get y r := by
  have eq : (x &&& active) + trim n ((y &&& active) - (x &&& active)) = y &&& active := by
    simpa only [leAt,beq_iff_eq] using ok
  have h := congrArg (fun v => get v r) eq
  change get _ r = get _ r at h
  rw [get_sum hr (fun i hi => by
      rw [get_and]
      exact Nat.add_lt_add (lt_of_le_of_lt Nat.and_le_left (hx i hi)) (trim_small hi _)),
    get_and,get_and,ha,get_and_all _ (get_lt ..),get_and_all _ (get_lt ..)] at h
  exact Nat.le.intro h

def up (n p : Nat) := trim n p + (p &&& fill n 1) + fill n 3
def down (n p : Nat) := p &&& fill n 126

theorem get_up {n r : Nat} (hr : r < n) (p : Nat) :
    get (up n p) r = unit p r + unit p r % 2 + 3 := by
  have a (i) (hi : i < n) : get (p &&& fill n 1) i = unit p i % 2 := by
    rw [get_and,get_fill hi (by decide),unit,← Nat.and_two_pow_sub_one_eq_mod _ 1,Nat.and_assoc]
    rfl
  have b (i) (hi : i < n) :
      get (trim n p + (p &&& fill n 1)) i = unit p i + unit p i % 2 := by
    rw [get_sum hi (fun j hj => by rw [get_trim hj,a j hj];have := unit_lt p j;omega),
      get_trim hi,a i hi]
  rw [up,get_sum hr (fun i hi => by rw [get_fill hi (by decide),b i hi];have := unit_lt p i;omega),
    b r hr,get_fill hr (by decide)]

theorem get_down {n r : Nat} (hr : r < n) (p : Nat) :
    get (down n p) r = unit p r - unit p r % 2 := by
  rw [down,get_and,get_fill hr (by decide),unit]
  have : get p r < 256 := get_lt ..
  generalize get p r = z at *
  exact (by decide +kernel : ∀ z : Fin 256, z.val &&& 126 = (z.val &&& 127) - (z.val &&& 127) % 2) ⟨z,this⟩

end H30.Cert
