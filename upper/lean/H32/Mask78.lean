module
public import H32.Eleven78
public import H32.DryScene78
public import Sharp.DryMasks
public import Sharp.SparseP9_8_10
public import Sharp.SparseP9_9_9
@[expose] public section

/-! Read each side in its given or mirrored orientation. In the shifted
coordinates it suffices to test gate 14 for (9,9,11) and gates 13,14
for (9,10,10). -/
namespace H30.Dry
open H30.Finite H30.Cert H30.Cert.W11
variable {xs ys zs : List Hit} {s f r : Bool} {g i a : Nat}

def tag78 (f : Bool) (xs : List Hit) := mask (if f then mirrorPath xs else xs)
def side78 (f s : Bool) := if f then !s else s

theorem hit78 (h : bit (tag78 f xs) (side78 f s) g i = true) :
    (⟨s,g,i⟩ : Hit) ∈ xs := by
  have e := bit_hit h
  cases f
  · exact e
  · simp only [mirrorPath,ite_true,List.mem_map,List.mem_reverse] at e
    obtain ⟨x,hx,eq⟩ := e
    have e' := congrArg Hit.flip eq
    rw [Hit.flip_flip] at e'
    rw [e'] at hx
    simpa [Hit.flip,side78] using hx

def clash78 (gates : List Nat) (a : Nat) (f r : Bool) (u v : Nat) : Bool :=
  gates.any fun g => (List.range (g-a-1)).any fun j =>
    bit u (side78 f false) g (j+1) && bit v (side78 r true) g (g-a-1-j)

theorem clear78 {gates : List Nat} (range : ∀ g ∈ gates, 13 ≤ g ∧ g ≤ 15)
    (f r : Bool) (av : Avoid a xs ys) :
    clash78 gates a f r (tag78 f xs) (tag78 r ys) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨g,hg,p⟩ := List.any_eq_true.mp h
  obtain ⟨j,hj,q⟩ := List.any_eq_true.mp p
  rw [List.mem_range] at hj
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp q
  have := av _ (hit78 l) _ (hit78 r) rfl rfl (range g hg).1 (range g hg).2 rfl
  simp only at this
  omega

def cover78 (u : Nat) (more : Bool) : Bool :=
  bit u false 14 3 && bit u false 14 1 && (!more || bit u false 14 2)

def pins78 (u v : Nat) :=
  (cover78 u true && cover78 v false) || (cover78 u false && cover78 v true)

theorem force78 : (p9_8_10.all fun u => p9_8_10.all fun v =>
    clash78 [14] 10 true false u v || pins78 u v) = true := by decide +kernel

theorem at78 {m : Nat} {more : Bool} (c : cover78 m more = true)
    (h : i=3 ∨ i=5 ∨ (more=true ∧ i=4)) : bit m false 14 (6-i) = true := by
  simp only [cover78,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at c
  rcases h with rfl|rfl|⟨rfl,rfl⟩
  · exact c.1.1
  · exact c.1.2
  · exact c.2.resolve_left (by decide)

theorem ban78 (a : Avoid 8 ys zs) (b : Avoid 8 zs xs)
    (u : cover78 (tag78 true xs) true = true)
    (v : cover78 (tag78 false ys) false = true) :
    ∀ e ∈ zs, unblocked78 e := by
  intro e he g bad
  unfold blocked78 at bad
  cases side : e.second
  · have l := @hit78 xs true true 14 (6-e.i) (at78 u (by tauto))
    have := b _ he _ l side rfl (by omega) (by omega) g
    simp only at this
    omega
  · have l := @hit78 ys false false 14 (6-e.i) (at78 v (by simpa [side] using bad))
    have := a _ l _ he rfl side (by simp only;omega) (by simp only;omega) g.symm
    simp only at this
    omega

theorem ban_rev78 (a : Avoid 8 ys zs) (b : Avoid 8 zs xs)
    (u : cover78 (tag78 true xs) false = true)
    (v : cover78 (tag78 false ys) true = true) :
    ∀ e ∈ mirrorPath zs, unblocked78 e := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  rw [List.mem_reverse] at hx
  simp only [unblocked78,blocked78,Hit.flip,Bool.not_eq_false']
  intro g bad
  cases side : x.second
  · have l := @hit78 xs true true 14 (6-x.i) (at78 u (by simpa [side] using bad))
    have := b _ hx _ l side rfl (by omega) (by omega) g
    simp only at this
    omega
  · have l := @hit78 ys false false 14 (6-x.i) (at78 v (by tauto))
    have := a _ l _ hx rfl side (by simp only;omega) (by simp only;omega) g.symm
    simp only at this
    omega

theorem no_eleven78 (D : DryCycle78 9 9 11 xs ys zs)
    (cap : WCap 11 8 8 41) (ban : BanCap78) : False := by
  have x := W9_8_10.bound D.left.mirrored
  have y := W9_8_10.bound D.middle
  have z := cap D.right
  have h := D.high
  rw [weight_mirrored] at x
  have u : tag78 true xs ∈ p9_8_10 :=
    Sparse.P9_8_10.m9_8_10 D.left.mirrored (by simp only [ite_true,weight_mirrored]; omega)
  have v : tag78 false ys ∈ p9_8_10 := Sparse.P9_8_10.m9_8_10 D.middle (by simp;omega)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp force78 _ u) _ v
  have cl := clear78 (gates:=[14]) (by simp) true false D.third
  rw [cl,Bool.false_or] at ok
  rcases Bool.or_eq_true_iff.mp ok with pair|pair <;>
    obtain ⟨cx,cy⟩ := Bool.and_eq_true_iff.mp pair
  · have := ban zs D.right (ban78 D.first D.second cx cy)
    omega
  · have w := ban _ D.right.mirrored (ban_rev78 D.first D.second cx cy)
    rw [weight_mirrored] at w
    omega

end H30.Dry
