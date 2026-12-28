module

public import Sharp.DryCells

@[expose] public section

/-! The no-free terminal joins. Each directed compatibility test is a
literal check of complementary indices. Filtering by the two edges at a
top mask avoids evaluating the third edge for impossible triples. -/
namespace H30.Dry
open H30.Finite

def bit (m : Nat) (s : Bool) (g i : Nat) : Bool :=
  decide (13 ≤ g ∧ g ≤ 15 ∧ 1 ≤ i ∧ i ≤ 8) &&
    m.testBit (Hit.bit ⟨s,g,i⟩)

def clash (a u v : Nat) : Bool :=
  [13,14,15].any fun g => (List.range (g-a-1)).any fun j =>
    bit u false g (j+1) && bit v true g (g-a-1-j)

theorem bit_hit {hs : List Hit} {s : Bool} {g i : Nat}
    (h : bit (mask hs) s g i = true) : (⟨s,g,i⟩ : Hit) ∈ hs := by
  simp only [bit,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (mask_hit (h:=⟨s,g,i⟩) ⟨h.1.1,h.1.2.1⟩ h.1.2.2).mp h.2

theorem clear {a : Nat} {xs ys : List Hit} (av : Avoid a xs ys) :
    clash a (mask xs) (mask ys) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨g,hg,p⟩ := List.any_eq_true.mp h
  obtain ⟨j,hj,q⟩ := List.any_eq_true.mp p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rw [List.mem_range] at hj
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp q
  have := av _ (bit_hit l) _ (bit_hit r) rfl rfl (by simp only;omega)
    (by simp only;omega) rfl
  simp only at this
  omega

def rectangles (a : Nat) (xs ys : List Nat) : Bool :=
  xs.all fun x => ys.all fun y => clash a x y

def highs := topTags ++ nextTags

def cycleTest := topTags.all fun u =>
  rectangles 9 (highs.filter fun v => !clash 9 u v) (highs.filter fun w => !clash 9 w u)

/-- Four specific cells which must be missing on both faces after two
compatible top groups. -/
def stops : List (Nat × Nat) := [(13,2),(14,2),(14,4),(15,2)]

def pins (u v : Nat) : Bool :=
  stops.all fun p =>
    bit u true p.1 (p.1-9-p.2) && bit v false p.1 (p.1-9-p.2)

def pinTest := topTags.all fun u =>
  topTags.all fun v => clash 9 u v || pins u v

set_option maxHeartbeats 0 in
theorem rectangular : rectangles 8 p9_8_10 p10_9_8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cyclic : cycleTest = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pinning : pinTest = true := by decide +kernel

theorem no_rectangle {xs ys : List Hit}
    (hx : mask xs ∈ p9_8_10) (hy : mask ys ∈ p10_9_8) (a : Avoid 8 xs ys) : False := by
  have bad := List.all_eq_true.mp (List.all_eq_true.mp rectangular _ hx) _ hy
  rw [clear a] at bad
  contradiction

theorem no_triangle {xs ys zs : List Hit}
    (hx : mask xs ∈ topTags) (hy : mask ys ∈ highs) (hz : mask zs ∈ highs)
    (a : Avoid 9 xs ys) (b : Avoid 9 ys zs) (c : Avoid 9 zs xs) : False := by
  have r := List.all_eq_true.mp cyclic _ hx
  have q := List.all_eq_true.mp r _ (List.mem_filter.mpr ⟨hy,by simp [clear a]⟩)
  have bad := List.all_eq_true.mp q _ (List.mem_filter.mpr ⟨hz,by simp [clear c]⟩)
  rw [clear b] at bad
  contradiction

theorem forced {xs ys zs : List Hit}
    (hx : mask xs ∈ topTags) (hy : mask ys ∈ topTags)
    (a : Avoid 9 xs ys) (b : Avoid 9 ys zs) (c : Avoid 9 zs xs) : Banned zs := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp pinning _ hx) _ hy
  rw [clear a,Bool.false_or] at ok
  rintro h hm bad
  have stop : (h.g,h.i) ∈ stops := by
    simp only [stops,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    tauto
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ stop)
  cases e : h.second
  · have ne := c h hm _ (bit_hit p) e rfl (by omega) (by omega) rfl
    simp only at ne
    omega
  · have ne := b _ (bit_hit q) h hm rfl e (by simp only;omega) (by simp only;omega) rfl
    simp only at ne
    omega

end H30.Dry
