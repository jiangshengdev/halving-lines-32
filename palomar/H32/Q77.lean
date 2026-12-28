module

@[expose] public section

/-! Integer witness from the independent 32-label resident-path search.
The coordinates are in the exact row order of lower/Q77.txt. -/

namespace H32.Witness77

abbrev ZPoint := Int × Int

def Q : List ZPoint :=
  [(0, 0),
   (488, 517),
   (871, 953),
   (1200, 1238),
   (1363, 1558),
   (1717, 1734),
   (1866, 1764),
   (1897, 2256),
   (2514, 2246),
   (2284, 3488),
   (2019, 4833),
   (2672, 4393),
   (2056, 5758),
   (1615, 6813),
   (1062, 7927),
   (384, 9263),
   (783, 8517),
   (1536, 7147),
   (2052, 6233),
   (2893, 4961),
   (4627, 2181),
   (4239, 3379),
   (5181, 2258),
   (5721, 2296),
   (6263, 1791),
   (6565, 1708),
   (7194, 1479),
   (7734, 1139),
   (8330, 863),
   (9088, 465),
   (0, 10000),
   (10000, 0)]

def area (a b c : ZPoint) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- For distinct endpoints, only those endpoints may have zero determinant. -/
def general (a b : ZPoint) : Bool :=
  decide (a = b) || Q.all fun c => decide (area a b c ≠ 0) || decide (c = a) || decide (c = b)

def left (a b : ZPoint) : Nat :=
  (Q.filter fun c => decide (0 < area a b c)).length

/-- Reversing the pair converts the right half-plane into a left half-plane. -/
def halves (a b : ZPoint) : Bool :=
  left a b == 15 && left b a == 15

def degree (a : ZPoint) : Nat := (Q.filter (halves a)).length

theorem distinct : Q.Nodup := by decide +kernel

set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 10000000 in
theorem position : (Q.all fun a => Q.all (general a)) = true := by decide +kernel

-- Each unordered pair appears in both endpoint orders.
set_option maxHeartbeats 10000000 in
theorem count : (Q.map degree).sum = 154 := by decide +kernel

theorem area_ne_zero (a b c : ZPoint) (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : area a b c ≠ 0 := by
  have row := List.all_eq_true.mp position a ha
  have pair := List.all_eq_true.mp row b hb
  simp only [general, Bool.or_eq_true, decide_eq_true_eq, hab, false_or] at pair
  have triple := List.all_eq_true.mp pair c hc
  simp only [Bool.or_eq_true, decide_eq_true_eq, hca, hcb, or_false] at triple
  exact triple

end H32.Witness77
