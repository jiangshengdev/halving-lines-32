module
public import H32.Rare26
public import H32.Force26
public import H32.CaseMore26
@[expose] public section

/-! With at most one unit of slack, the four-gate budget still forces
zero spare labels. Its two cyclic size classes have separate certificates. -/
namespace H30
noncomputable section
open Chip
variable {α : Type} {s : Finset α} {A B C : Leg s} {X Y Z : Plan26}

theorem Word.task248 (w : Sweep s) (W : Window w.L) (n : s.card=29) (q : w.shallow 11 ≤ 247)
    (high : 75 ≤ w.gates W 15) :
    ∃ (T : Trim w) (A B C : Leg T.core) (X Y Z : Plan26),
      Task26 A B C X Y Z ∧ shapeMore26 (A.home 11).card (B.home 11).card (C.home 11).card := by
  obtain ⟨D⟩ := (w.motion (by omega)).cuts_exist
  let T := Word.poles26 D
  obtain ⟨K,low,big⟩ := T.budget26 n
  obtain ⟨e,shape⟩ := K.one_shape26 rare26 (by omega) (by omega)
  obtain ⟨X,Y,Z,c,p,h⟩ := Word.plans26 D W n high
  have task : Task26 (T.inner.leg₀ T.W) (T.inner.leg₁ T.W) (T.inner.leg₂ T.W) X Y Z :=
    ⟨K,e,c,p,h⟩
  rcases shape with a|b|c
  · exact ⟨T,_,_,_,X,Y,Z,task,a⟩
  · exact ⟨T,_,_,_,Y,Z,X,task.rot,b⟩
  · exact ⟨T,_,_,_,Z,X,Y,task.rot.rot,c⟩

theorem Task26.impossibleExtra (D : Task26 A B C X Y Z)
    (sizes : (A.home 11).card=8 ∧ (B.home 11).card=8 ∧ (C.home 11).card=10)
    (prices : PricesMore) (ends : LastMore) : False := by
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
  exact extra prices ends x y z xy yz zx D.switches D.positive D.target26

theorem Word.shallow248_of_checks (w : Sweep s) (W : Window w.L) (n : s.card=29)
    (high : 75 ≤ w.gates W 15) (prices : Prices) (ends : Ends)
    (more : PricesMore) (last : LastMore) : 248 ≤ w.shallow 11 := by
  by_contra! small
  obtain ⟨_,_,_,_,_,_,_,D,sizes⟩ := w.task248 W n (by omega) high
  rcases sizes with h|h
  · exact D.impossible h prices ends
  · exact D.impossibleExtra h more last

end
end H30
