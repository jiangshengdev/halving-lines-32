module
public import H32.Case26
@[expose] public section

/-! An arithmetic fork with seven leaves. Wide envelopes suffice for
the first step. At the leaves the actual direction of the single switch
is retained and all common-arc mask tests are required. -/
namespace H30
noncomputable section
open Chip

variable {α : Type} {s : Finset α} {A B C : Leg s} {X Y Z : Plan26}

set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 2000000 in
theorem Chip.seven (ends : Ends) {a b c x y z : Nat}
    (left : Covers (board26 8 9 9 Z Y) x a) (mid : Covers (board26 9 8 9 X Z) y b)
    (right : Covers (board26 9 9 8 Y X) z c)
    (ab : conflict 9 a b=false) (bc : conflict 8 b c=false) (ca : conflict 9 c a=false)
    (xp : X.pos=1) (yp : Y.pos=1) (zp : Z.pos=1) (r : X.r+Y.r+Z.r ≤ 1)
    (lx : x≤26) (ly : y≤31) (lz : z≤31)
    (high : 87+X.r+Y.r+Z.r ≤ x+y+z) : False := by
  have := X.start
  have := Y.start
  have := Z.start
  unfold Plan26.pos Plan26.plus at xp yp zp
  have f : EndCase X.s X.r Y.s Y.r Z.s Z.r := by
    have cases : (X.s=1 ∧ X.r=0 ∧ Y.s=1 ∧ Y.r=0 ∧ Z.s=1 ∧ Z.r=0) ∨
      (X.s=0 ∧ X.r=1 ∧ Y.s=1 ∧ Y.r=0 ∧ Z.s=1 ∧ Z.r=0) ∨
      (X.s=1 ∧ X.r=1 ∧ Y.s=1 ∧ Y.r=0 ∧ Z.s=1 ∧ Z.r=0) ∨
      (X.s=1 ∧ X.r=0 ∧ Y.s=0 ∧ Y.r=1 ∧ Z.s=1 ∧ Z.r=0) ∨
      (X.s=1 ∧ X.r=0 ∧ Y.s=1 ∧ Y.r=1 ∧ Z.s=1 ∧ Z.r=0) ∨
      (X.s=1 ∧ X.r=0 ∧ Y.s=1 ∧ Y.r=0 ∧ Z.s=0 ∧ Z.r=1) ∨
      (X.s=1 ∧ X.r=0 ∧ Y.s=1 ∧ Y.r=0 ∧ Z.s=1 ∧ Z.r=1) := by omega
    rcases cases with h|h|h|h|h|h|h <;>
      obtain ⟨p,q,l,t,u,v⟩ := h <;> rw [p,q,l,t,u,v]
    · exact @ends.all
    · exact @ends.a0
    · exact @ends.a1
    · exact @ends.b0
    · exact @ends.b1
    · exact @ends.c0
    · exact @ends.c1
  exact f left mid right ab bc ca lx ly lz high

theorem Chip.force (prices : Prices) (ends : Ends) {a b c x y z : Nat}
    (left : Covers (board26 8 9 9 Z Y) x a) (mid : Covers (board26 9 8 9 X Z) y b)
    (right : Covers (board26 9 9 8 Y X) z c)
    (ab : conflict 9 a b=false) (bc : conflict 8 b c=false) (ca : conflict 9 c a=false)
    (switches : X.r+Y.r+Z.r ≤ 3) (positive : X.pos+Y.pos+Z.pos ≤ 3)
    (high : 87 + (X.r+Y.r+Z.r) + 3*(3-(X.pos+Y.pos+Z.pos)) ≤ x+y+z) : False := by
  have h := eight prices (by omega) left
  obtain ⟨b0,b1,b2⟩ := nine prices.two (by decide) (by omega) mid
  obtain ⟨c0,c1,c2⟩ := nine prices.three (by decide) (by omega) right
  have notzero : 0<X.pos ∧ 0<Y.pos ∧ 0<Z.pos := by
    by_contra no
    have weak : x+y+z≤88 := by omega
    have r : X.r+Y.r+Z.r ≤ 1 := by omega
    have := X.start
    have := Y.start
    have := Z.start
    unfold Plan26.pos Plan26.plus at no high positive
    omega
  have bnd := b1 (by omega) (by omega)
  have cn := c1 (by omega) (by omega)
  exact seven ends left mid right ab bc ca (by omega) (by omega) (by omega)
    (by omega) h bnd cn (by omega)

theorem Task26.impossible (D : Task26 A B C X Y Z)
    (sizes : good26 (A.home 11).card (B.home 11).card (C.home 11).card)
    (prices : Prices) (ends : Ends) : False := by
  obtain ⟨a,left⟩ := D.rot.rot.group26
  obtain ⟨b,mid⟩ := D.group26
  obtain ⟨c,right⟩ := D.rot.group26
  have x := left.score
  have y := mid.score
  have z := right.score
  have yz := D.clear26 mid right
  have zx := D.rot.clear26 right left
  have xy := D.rot.rot.clear26 left mid
  obtain ⟨ea,eb,ec⟩ := sizes
  simp only [ea,eb,ec] at x y z yz zx xy
  exact force prices ends x y z xy yz zx D.switches D.positive D.target26

theorem Word.shallow247_of_books (w : Sweep s) (W : Window w.L) (n : s.card=29)
    (high : 75 ≤ w.gates W 15) (prices : Prices) (ends : Ends) :
    247 ≤ w.shallow 11 := by
  by_contra! small
  obtain ⟨_,_,_,_,_,_,_,D,sizes⟩ := w.task26 W n (by omega) high
  exact D.impossible sizes prices ends

end
end H30
