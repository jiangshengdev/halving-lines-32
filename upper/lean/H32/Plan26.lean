module
public import H32.Pole26
@[expose] public section

/-! A run index for the inner sweep. The clock is sampled only after the
opening pole departs, and extended backwards by a constant on its arc.
Empty runs and endpoint changes are allowed. -/
namespace H30

structure Plan26 where
  s : Nat
  r : Nat
  start : s ≤ 1
  f : Nat → Nat
  mono : ∀ {t u}, t ≤ u → f t ≤ f u
  cap : ∀ t, f t ≤ r

namespace Plan26
variable (F : Plan26)
def plus (j : Nat) := (F.s + j + 1) / 2
def pos := F.plus F.r
def height (t : Nat) := 13 + (F.s + F.f t)%2
theorem range (t : Nat) : 13 ≤ F.height t ∧ F.height t ≤ 14 := by unfold height;omega
theorem gain (t u : Nat) (le : t ≤ u) :
    F.height u + F.plus (F.f t) ≤ F.height t + F.plus (F.f u) := by
  have := F.mono le
  unfold height plus
  omega
theorem base (t : Nat) : F.height t ≤ 13 + F.plus (F.f t) := by
  unfold height plus
  omega
theorem limit (t : Nat) : F.plus (F.f t) ≤ F.pos := by
  have := F.cap t
  unfold pos plus
  omega
end Plan26

namespace Window
variable {L : Nat} (W : Window L)
def plan26 (a b u : Nat) : Plan26 where
  s := 1 - W.clock u % 2
  r := W.clock b - W.clock u
  start := by omega
  f t := min (W.clock (a+t)-W.clock u) (W.clock b-W.clock u)
  mono := by
    intro t v le
    have := W.clock_mono (Nat.add_le_add_left le a)
    omega
  cap _ := min_le_right _ _

theorem plan26_price {a b u : Nat} (lo : a ≤ u) (hi : u ≤ b) :
    2*(W.plan26 a b u).pos + W.clock a + W.clock b % 2 + W.clock a % 2 ≤
      W.clock b + 2 := by
  have := W.clock_mono lo
  have := W.clock_mono hi
  simp only [Plan26.pos,Plan26.plus,plan26]
  omega

theorem plan26_total (U : Window L) (pos : 0 < L) {x y z : Nat}
    (x1 : U.a ≤ x) (x2 : x ≤ U.b)
    (y1 : U.b+L ≤ y) (y2 : y ≤ U.c+L)
    (z1 : U.c ≤ z) (z2 : z ≤ U.a+L) :
    (W.plan26 U.a U.b x).pos + (W.plan26 (U.b+L) (U.c+L) y).pos +
      (W.plan26 U.c (U.a+L) z).pos ≤ 3 ∧
    (W.plan26 U.a U.b x).r + (W.plan26 (U.b+L) (U.c+L) y).r +
      (W.plan26 U.c (U.a+L) z).r ≤ 3 := by
  have := W.clock_shift pos U.a
  have := W.clock_shift pos U.b
  have := W.clock_shift pos U.c
  constructor
  · have := W.plan26_price x1 x2
    have := W.plan26_price y1 y2
    have := W.plan26_price z1 z2
    omega
  · have := W.clock_mono x1
    have := W.clock_mono y1
    have := W.clock_mono z1
    have := W.clock_mono x2
    have := W.clock_mono y2
    have := W.clock_mono z2
    simp only [plan26]
    omega
end Window

noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {w : Sweep s}

def Leg.score26 (A : Leg s) (F : Plan26) :=
  span 0 A.len (fun t => A.atom (fun _ _ i => i=F.height t) t)

def Word.keep26 (w : Sweep s) (u : Finset α) (W : Window w.L) (t : Nat) :=
  w.score (fun x y i => x ∈ u ∧ y ∈ u ∧ i=w.chosen26 W t) t

namespace Trim
variable (T : Trim w) (W : Window w.L)
theorem cover26 (n : s.card=29) :
    w.gates W 15 ≤ T.W.sum (w.keep26 T.core W) +
      w.charge26 W T.p + w.charge26 W T.q + w.charge26 W T.r := by
  rw [← w.central26_sum W n T.W]
  unfold Word.charge26
  rw [← T.W.sum_period (w.pole26_period W n T.p),← T.W.sum_period (w.pole26_period W n T.q),
    ← T.W.sum_period (w.pole26_period W n T.r),← T.W.sum_add,← T.W.sum_add,← T.W.sum_add]
  apply T.W.sum_mono
  intro t _
  unfold Word.central26 Word.gate Word.event Word.keep26 Word.pole26 Word.atPole
  by_cases h : ∃ x y, w.step t x y
  · obtain ⟨x,y,e⟩ := h
    simp only [w.score_of_step e]
    by_cases g : w.rank t y=w.chosen26 W t
    · have xx := (w.domain e.1).1
      have yy := (w.domain e.1).2
      by_cases xy : x ∈ T.core ∧ y ∈ T.core
      · rw [hit_yes g,hit_yes (p:=x ∈ T.core ∧ y ∈ T.core ∧ w.rank t y=w.chosen26 W t) ⟨xy.1,xy.2,g⟩]; omega
      · have ex : T.p=x ∨ T.p=y ∨ T.q=x ∨ T.q=y ∨ T.r=x ∨ T.r=y := by
          by_cases q : x ∈ T.core
          · rcases T.excluded yy (fun h => xy ⟨q,h⟩) with u|u|u <;> tauto
          · rcases T.excluded xx q with u|u|u <;> tauto
        rw [hit_yes g]
        rcases ex with h|h|h|h|h|h
        · rw [hit_yes (p:=(T.p=x ∨ T.p=y) ∧ w.rank t y=w.chosen26 W t) ⟨Or.inl h,g⟩];omega
        · rw [hit_yes (p:=(T.p=x ∨ T.p=y) ∧ w.rank t y=w.chosen26 W t) ⟨Or.inr h,g⟩];omega
        · rw [hit_yes (p:=(T.q=x ∨ T.q=y) ∧ w.rank t y=w.chosen26 W t) ⟨Or.inl h,g⟩];omega
        · rw [hit_yes (p:=(T.q=x ∨ T.q=y) ∧ w.rank t y=w.chosen26 W t) ⟨Or.inr h,g⟩];omega
        · rw [hit_yes (p:=(T.r=x ∨ T.r=y) ∧ w.rank t y=w.chosen26 W t) ⟨Or.inl h,g⟩];omega
        · rw [hit_yes (p:=(T.r=x ∨ T.r=y) ∧ w.rank t y=w.chosen26 W t) ⟨Or.inr h,g⟩];omega
    · rw [hit_no g];omega
  · simp only [w.score_idle h,Nat.add_zero,le_refl]

theorem on_leg26 (n : s.card=29) {p : α} {u : Nat} (A : Leg T.core)
    (eq : A.w=T.inner) (forward : A.back=false) (deleted : p ∉ T.core)
    (arc : ∀ t, A.a ≤ t → t < A.b → T.W.covers t)
    (H : w.Start26 W p A.a A.b u) :
    span A.a A.b (w.keep26 T.core W) ≤ A.score26 (W.plan26 A.a A.b u) := by
  rw [span.to_zero A.ab]
  apply span.mono (Nat.zero_le A.len)
  intro t _ ht
  apply hit_mono
  rintro ⟨x,y,e,hx,hy,g⟩
  have start : A.a ≤ A.a+t := by omega
  have last : A.a+t < A.b := by unfold Leg.len at ht;omega
  have selected : Word.both26 (w.rank (A.a+t) y) := by
    unfold Word.both26
    unfold Word.chosen26 at g
    omega
  have passed : u < A.a+t := by
    by_contra! before
    rcases H.blocks start before e selected with rfl|rfl
    · exact deleted hx
    · exact deleted hy
  have d := T.step.mpr ⟨hx,hy,e⟩
  have h := T.lift (arc _ start last) d
  have pre := h.front
  have post := h.back
  refine ⟨x,y,?_,?_⟩
  · rw [A.forward_step forward ht,eq]
    exact d
  · rw [Leg.rank,A.forward_stamp forward,eq]
    have := W.clock_mono passed.le
    have := W.clock_mono last.le
    unfold Word.chosen26 at g
    simp only [Plan26.height,Window.plan26]
    omega

end Trim
end
end H30
