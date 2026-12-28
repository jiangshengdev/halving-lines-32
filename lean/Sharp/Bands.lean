module

public import Sharp.BoxSymm

@[expose] public section

/-! Apply the certified band prices after sorting the resident projection.
The two disjuncts in Box.fits concern the two time orientations. -/
namespace H30.Budget
open H30.Finite

theorem Box.from_fit {w : Box} {k a b e f : Nat} {x y : List Nat} {hs : List Hit}
    (good : w.Sound) (fits : w.fits k a b e f x y = true)
    (path : Projection k a b none 0 hs) (positions : capOnBothSides a b x y hs)
    (left : faceLow false hs = e) (right : faceLow true hs = f) :
    three hs ≤ w.price := by
  rcases Bool.or_eq_true_iff.mp fits with direct|reverse
  · exact Box.from_direct good direct path positions left right
  · rw [← Wing.three_mirror hs]
    exact Box.from_direct good reverse path.mirrored positions.mirrored
      (by rw [Wing.low_mirror];exact right)
      (by rw [← Wing.low_mirror,mirrorPath_twice];exact left)

theorem bands_of_boxes {α : Type} (s : Finset α) (good : ∀ w ∈ boxes, w.Sound) : Bands s := by
  intro A B C P w hw fits
  obtain ⟨hs,q⟩ := P.sorted_profile
  rw [← q.area]
  exact Box.from_fit (good w hw) fits q.path q.caps q.low_left q.low_right

end H30.Budget
