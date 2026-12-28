module

public import Sharp.W11Sound

@[expose] public section

/-! The first Lehmer digit selects one of eleven pages. Only local gate
one changes this digit. Its source and target have the same nine-label
suffix, hence we need just one contiguous comparison per ordered pair. -/
namespace H30.Cert.W11
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {i j g k h t n a b u d p q r s y z x : Nat} {v w : List Nat}


variable {P Q : Plane}

def span (h : Nat) := fact 9/fact h
def slice (h x a : Nat) := x >>> (8*(span h*a))

def bridge (h g x y : Nat) : Bool :=
  let n := span h
  let b := if g=1 then up n y else trim n y
  trim n b == b && guards n 0 (fill n 128) b (trim n x)

def frontCheck (h g : Nat) (P : Plane) (a : Nat) : Bool :=
  (List.range 10).all fun b =>
    decide (b<a) || bridge h g (slice h (page P a) b) (slice h (page P (b+1)) a)

theorem bridge_sound (ok : bridge h g x y = true) (sd : d < span h) :
    unit y d + (if g=1 then unit y d % 2 + 3 else 0) ≤ unit x d := by
  let n := span h
  let e := if g=1 then up n y else trim n y
  have done := Bool.and_eq_true_iff.mp ok
  have eq : trim n e = e := eq_of_beq done.1
  have lo : ∀ j, j < n → get e j < 128 := by
    intro j hj
    rw [← eq]; exact trim_small hj _
  have active : lit (fill n 128) d := by
    unfold lit;rw [get_fill sd (by decide)];decide
  have r : get e (d+0) ≤ get (trim n x) d :=
    guards_sound done.2 (show d+0<n from sd) active lo (fun _ m => trim_small m _)
  rw [Nat.add_zero,get_trim sd] at r
  unfold e at r
  split
  next yes => rw [ite_eq_left yes,get_up sd,Nat.add_assoc] at r;exact r
  next no => rw [ite_eq_right no,get_trim sd] at r;exact r

theorem slice_unit (x h a d : Nat) :
    unit (slice h x a) d = unit x (span h*a+d) := by
  rw [slice,unit,get_shr,Nat.add_comm]
  rfl

structure Book (h g : Nat) (P Q : Plane) : Prop where
  rows : ∀ a, a < 11 → Priced h g (page P a) (page Q a)
  front : ∀ a, a < 10 → frontCheck h g P a = true

def score (h : Nat) (P : Plane) : List Nat → Nat
  | [] => 0
  | z::l => unit (page P (less z l)) (rank l/fact h)

def value (h : Nat) (P : Plane) (seen : Bool) (v : List Nat) :=
  (score h P v + seen.toNat)/2

namespace Book
variable (B : Book h g P Q)
include B

theorem cut : h ≤ 3 := (B.rows 0 (by decide)).range.1

theorem first (xy : x < y) (len : v.length=9) :
    score h P (y::x::v) + (if g=1 then score h P (y::x::v)%2+3 else 0)
      ≤ score h P (x::y::v) := by
  have le := Wing.less_mono xy.le v
  have lt : less y v < 10 := by
    have m : less y v ≤ v.length := List.countP_le_length
    omega
  have hd : rank v /fact h < span h :=
    small (by have := B.cut;omega) (by rw [← len];exact rank_lt v)
  have ok := List.all_eq_true.mp (B.front (less x v) (by omega)) _ (List.mem_range.mpr lt)
  have bridge := (Bool.or_eq_true_iff.mp ok).resolve_left (by simp [Nat.not_lt.mpr le])
  have applies := bridge_sound bridge hd
  rw [slice_unit,slice_unit] at applies
  have dx : less x (y::v) = less x v := by simp [less,Nat.not_lt_of_ge xy.le]
  have dy : less y (x::v) = less y v+1 := by simp [less,xy]
  have index (z : Nat) : rank (z::v)/fact h = span h*less z v + rank v/fact h := by
    rw [rank,len,← factor (by have := B.cut;omega : h ≤ 9),Nat.mul_assoc,Nat.mul_add_div (fact_pos _)]
    rfl
  simp only [score,dx,dy,index]
  exact applies

theorem tail (step : Asc v i w) (len : v.length = 10) (x : Nat) :
    score h P (x::w) + (if g=i+1 then score h P (x::w)%2+3 else 0)
      ≤ score h P (x::v) := by
  have eq : less x v = less x w := List.Perm.countP_eq _ step.perm
  have m : less x v ≤ v.length := List.countP_le_length
  have hv : rank v/fact h < states h :=
    small (by have := B.cut;omega) (by rw [← len];exact rank_lt _)
  have hw : rank w/fact h < states h :=
    small (by have := B.cut;omega) (by rw [← len,step.perm.length_eq];exact rank_lt _)
  have bounds := step.range
  have z := (B.rows (less x v) (by omega)).edge (by omega) hv hw (compressed h step len)
  simp only [show g+(10-i)=11 ↔ g=i+1 by omega] at z
  simp only [score,← eq]
  exact z

theorem move (step : Asc v i w) (len : v.length=11) :
    score h P w + (if g=i then score h P w%2+3 else 0) ≤ score h P v := by
  cases step with
  | @mk l r x y xy =>
    cases l with
    | nil => exact B.first xy (by simp at len;omega)
    | cons z l => exact B.tail (.mk l r xy) (by simp at len ⊢;omega) z

theorem skip (len : v.length=11) (seen : Bool) : value h Q false v ≤ value h P seen v := by
  cases v with
  | nil => simp at len
  | cons x v =>
    have m : less x v ≤ v.length := List.countP_le_length
    rw [List.length_cons] at len
    have hv : rank v/fact h < states h :=
      small (by have := B.cut;omega) (by rw [show 10=v.length by omega];exact rank_lt _)
    exact (B.rows (less x v) (by omega)).skip hv seen

end Book
end H30.Cert.W11
