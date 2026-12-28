module
public import H32.Meter26
@[expose] public section

/-! Count distinct (phase, outward index) cells at the chosen heights,
jointly on the two groups of each arc. The common tick is a monotonically
increasing address. Two sides cannot use the same address. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s U : Finset α} {A B C : Leg s} {X Y Z : Plan26}
variable {t u g i j : Nat}

namespace Leg
variable (D : Leg s) (F : Plan26)
def active26 (U : Finset α) (t : Nat) : Prop :=
  ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U ∧ D.rank t y=F.height t
def times26 (U : Finset α) (n : Nat) := (range n).filter (D.active26 F U)
def place26 (U : Finset α) (t : Nat) := (F.f t,D.front U (F.height t) t)
def spots26 (U : Finset α) (n : Nat) := (D.times26 F U n).image (D.place26 F U)
def distinct26 (U : Finset α) := (D.spots26 F U D.len).card

theorem active26_step {x y : α} (e : D.step t x y) (U : Finset α) :
    D.active26 F U t ↔ x ∈ U ∧ y ∈ U ∧ D.rank t y=F.height t := by
  refine ⟨?_,fun h => ⟨x,y,e,h⟩⟩
  rintro ⟨a,b,h,u⟩
  obtain ⟨rfl,rfl⟩ := D.single e h
  exact u

theorem spots26_succ (U : Finset α) (t : Nat) :
    D.spots26 F U (t+1) =
    if D.active26 F U t then insert (D.place26 F U t) (D.spots26 F U t) else D.spots26 F U t := by
  unfold spots26 times26
  rw [range_add_one,filter_insert]
  split <;> simp only [image_insert]

theorem times26_cell (sub : U ⊆ s) (m : t ∈ D.times26 F U D.len) :
    t ≤ D.len ∧ D.cell U (F.height t) (D.front U (F.height t) t) := by
  obtain ⟨_,x,y,e,hx,hy,g⟩ := mem_filter.mp m
  exact ⟨e.1.le,t,x,y,e,hx,hy,g,by rw [D.prior_eq sub (sub hy),g]⟩
end Leg

theorem distinct26_le (S : Finset Nat) (f : Nat → Nat × Nat) (tick : Nat → Nat)
    (share : ∀ t ∈ S, ∀ u ∈ S, tick t=tick u → f t=f u) :
    (S.image f).card ≤ (S.image tick).card := by
  let map (p : Nat) := if h : ∃ t ∈ S, tick t=p then f h.choose else (0,0)
  apply le_trans _ (card_image_le (s:=S.image tick) (f:=map))
  apply card_le_card
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨tick t,mem_image_of_mem _ ht,?_⟩
  have ok : ∃ u ∈ S, tick u=tick t := ⟨t,ht,rfl⟩
  unfold map
  rw [dite_eq_left ok]
  exact share _ ok.choose_spec.1 _ ht ok.choose_spec.2

def value26 (A B C : Leg s) (X Z : Plan26) :=
  2*(A.inner26 (B.home 11) X + C.inner26 (B.home 11) Z) -
    (A.distinct26 X (B.home 11) + C.distinct26 Z (B.home 11))

namespace Task26
variable (P : Task26 A B C X Y Z)
include P

theorem spots_limit26 :
    A.distinct26 X (B.home 11) + A.distinct26 X (C.home 11) + (A.home 11).card ≤
    14 + X.pos + X.r := by
  let U := B.home 11
  let V := C.home 11
  let tick := A.tick26 U X
  let S := A.times26 X U A.len
  let T := A.times26 X V A.len
  have left : A.distinct26 X U ≤ (S.image tick).card := by
    apply distinct26_le
    intro t mt u mu eq
    have ht := (A.times26_cell X (B.home_sub 11) mt).1
    have hu := (A.times26_cell X (B.home_sub 11) mu).1
    have d := P.tick26_eq ht hu eq
    exact Prod.ext d.1 d.2.2.1
  have right : A.distinct26 X V ≤ (T.image tick).card := by
    apply distinct26_le
    intro t mt u mu eq
    have ht := (A.times26_cell X (C.home_sub 11) mt).1
    have hu := (A.times26_cell X (C.home_sub 11) mu).1
    have d := P.tick26_eq ht hu eq
    exact Prod.ext d.1 d.2.2.2
  have sep : Disjoint (S.image tick) (T.image tick) := by
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨t,mt,rfl⟩ := mem_image.mp a
    obtain ⟨u,mu,eq⟩ := mem_image.mp b
    obtain ⟨ht,ct⟩ := A.times26_cell X (B.home_sub 11) mt
    obtain ⟨hu,cu⟩ := A.times26_cell X (C.home_sub 11) mu
    have d := P.tick26_eq hu ht eq
    rw [d.2.2.2,d.2.1] at cu
    have h := X.range t
    exact P.conflict26 h.1 h.2 ct cu (P.pair_sum26 (by omega) (by omega) ht)
  have sub : S.image tick ∪ T.image tick ⊆ range (14+X.pos+X.r-(A.home 11).card) := by
    intro i hi
    rw [← image_union] at hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    have ok : t ≤ A.len := by
      rcases mem_union.mp ht with a|b
      · exact (A.times26_cell X (B.home_sub 11) a).1
      · exact (A.times26_cell X (C.home_sub 11) b).1
    have := P.tick26_limit ok
    rw [mem_range]
    unfold tick U
    omega
  have bound := card_le_card sub
  rw [card_union_of_disjoint sep,card_range] at bound
  have := P.cap
  unfold U at left
  unfold V at right
  omega

theorem target26 :
    87 + (X.r+Y.r+Z.r) + 3*(3-(X.pos+Y.pos+Z.pos)) ≤
      value26 C A B Z Y + value26 A B C X Z + value26 B C A Y X := by
  have a := P.split26
  have b := P.rot.split26
  have c := P.rot.rot.split26
  have := P.mixed26_limit
  have := P.rot.mixed26_limit
  have := P.rot.rot.mixed26_limit
  have := P.spots_limit26
  have := P.rot.spots_limit26
  have := P.rot.rot.spots_limit26
  have pop := P.population
  rw [P.empty] at pop
  have := P.positive
  have := P.high
  unfold value26
  omega

end Task26
end
end H30
