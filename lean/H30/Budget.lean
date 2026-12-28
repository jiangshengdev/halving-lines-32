module

-- Adapted from jiangshengdev/halving-lines-28 (4fa7f19), H28/Budget.lean by src/derive.py
public import Std

@[expose] public section

/-!
Arithmetic for the deletion argument.  Gate r exchanges zero-based positions r-1 and r.
`front` is the number of deleted labels preceding the two meeting labels.  Thus an
inner gate r is lifted to r+front, and there are three extra labels in total.
-/
namespace H30.Budget

def layer (N r : Nat) := min (r-1) (N-r-1)

theorem mirror {N r : Nat} (hr : 1 ≤ r) (hN : r < N) :
    layer N (N-r) = layer N r := by
  unfold layer
  omega

theorem shallow_iff {N k r : Nat} :
    layer N r ≤ k ↔ r ≤ k+1 ∨ N ≤ r+k+1 := by
  unfold layer
  omega

theorem separate {n k : Nat} (small : 2*k+4 ≤ n) (positive : 1 ≤ k) :
    2*k ≤ n-3 ∧ (2 ≤ k → k-2 < layer (n-3) k) := by
  unfold layer
  omega

/-- Each polarity is an inequality, so that neither side ever relies on
assigning the odd middle slot by its numerical position alone. -/
def behind (p z : Nat) : Nat := if p < z then 1 else 0

def zone (n p q v : Nat) : Prop :=
  (p + n/2 < n ∧ n/2 ≤ q ∧ n/2 ≤ v) ∨
  (n/2 ≤ p ∧ q + n/2 < n ∧ n/2 ≤ v) ∨
  (n/2 ≤ p ∧ n/2 ≤ q ∧ v + n/2 < n)

/-- g-1 and g are the two occupied positions of a surviving pair after the
transition. The three poles have distinct positions, all outside those two. -/
structure Lift (n i g : Nat) : Prop where
  core : 1 ≤ i
  fits : i < n-3
  up : i ≤ g
  extra : g ≤ i+3
  front : g-i ≤ 1+(g-1-n/2)
  back : n-g-1 ≤ n/2 → 1 ≤ g-i


private theorem count_front {p q v m z : Nat} (hq : m ≤ q) (hv : m ≤ v) (diff : q ≠ v) :
    behind p z + behind q z + behind v z ≤ 1+(z-m) := by
  have a : behind p z ≤ 1 := by unfold behind; split <;> omega
  have b : behind q z + behind v z ≤ z-m := by
    unfold behind
    split <;> split <;> omega
  omega

private theorem count_back {n p g : Nat} (hp : p+n/2 < n) (pos : 1 ≤ g)
    (free : p ≠ g-1 ∧ p ≠ g) (right : n-g-1 ≤ n/2) :
    1 ≤ behind p (g-1) := by
  unfold behind
  split <;> omega

theorem lift_of_zone {n p q v i g : Nat} (side : zone n p q v)
    (idx : 1 ≤ i) (fits : i < n-3)
    (pair : g = i + behind p (g-1) + behind q (g-1) + behind v (g-1))
    (diff : p ≠ q ∧ p ≠ v ∧ q ≠ v)
    (free : (p ≠ g-1 ∧ p ≠ g) ∧ (q ≠ g-1 ∧ q ≠ g) ∧ (v ≠ g-1 ∧ v ≠ g)) :
    Lift n i g := by
  have one (x : Nat) : behind x (g-1) ≤ 1 := by unfold behind; split <;> omega
  have hp := one p
  have hq := one q
  have hv := one v
  refine ⟨idx, fits, by omega, by omega, ?_, ?_⟩
  · rcases side with ⟨_,b,c⟩|⟨a,_,c⟩|⟨a,b,_⟩
    · have := count_front (p:=p) (z:=g-1) b c diff.2.2; omega
    · have := count_front (p:=q) (z:=g-1) a c diff.2.1; omega
    · have := count_front (p:=v) (z:=g-1) a b diff.1; omega
  · intro right
    rcases side with ⟨a,_,_⟩|⟨_,b,_⟩|⟨_,_,c⟩
    · have := count_back a (by omega) free.1 right; omega
    · have := count_back b (by omega) free.2.1 right; omega
    · have := count_back c (by omega) free.2.2 right; omega

namespace Lift

variable {n i g k : Nat}

theorem shallow (w : Lift n i g) (small : 2*k+4 ≤ n) (positive : 1 ≤ k)
    (h : (2 ≤ k ∧ layer (n-3) i ≤ k-2) ∨ i = k) :
    layer n g ≤ k := by
  have up := w.up
  have extra := w.extra
  have lo := w.core
  have hi := w.fits
  have front := w.front
  have back := w.back
  unfold layer at *
  omega

theorem even_middle {m : Nat} (w : Lift (2*m) i g) (hm : 3 ≤ m) :
    g = m ↔ i = m-1 := by
  have up := w.up
  have extra := w.extra
  have left := w.front
  have right := w.back
  omega

end Lift
end H30.Budget
