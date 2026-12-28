module

public import Sharp.T11a
public import Sharp.T11b
public import Sharp.T11c

@[expose] public section

/-! Twelve eleven-label rectangles are covered by just three checks. The
cover below is tested against the same list that the budget lookup uses. -/
namespace H30.Cert
open H30.Budget

private def a : Box := ⟨11,7,7,0,0,[3,3],[8,8],36⟩
private def b : Box := ⟨11,7,7,0,0,[3,8],[7,8],37⟩
private def c : Box := ⟨11,7,7,0,0,[5,7],[7,7],36⟩

private def covers (v w : Box) : Bool :=
  v.direct w.k w.a w.b w.e w.f w.X w.Y && decide (v.price ≤ w.price)

private theorem checked : boxes.all (fun w =>
    decide (w.k ≠ 11) || covers a w || covers b w || covers c w) = true := by
  decide +kernel

private theorem from_larger {v w : Box} (p : v.Sound) (ok : covers v w = true) :
    w.Sound := by
  obtain ⟨good,cost⟩ := Bool.and_eq_true_iff.mp ok
  intro hs run pos left right
  exact (Box.from_direct p good run pos left right).trans (of_decide_eq_true cost)

theorem eleven (w : Box) (hw : w ∈ boxes) (hk : w.k = 11) : w.Sound := by
  have o := List.all_eq_true.mp checked w hw
  simp only [hk,ne_eq,not_true_eq_false,decide_false,Bool.false_or,Bool.or_eq_true] at o
  rcases o with (h|h)|h
  · exact fun {_} => from_larger T11a.sound h
  · exact fun {_} => from_larger T11b.sound h
  · exact fun {_} => from_larger T11c.sound h

end H30.Cert
