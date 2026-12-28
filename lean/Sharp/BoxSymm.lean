module

public import Sharp.BoxPath
public import Sharp.WingWalk

@[expose] public section

/-! Transfer a small-box estimate to the orientation used by the budget rows. -/
namespace H30
open H30.Finite
variable {k a b e f price : Nat} {X Y : List Nat} {hs : List Hit}

theorem capOnBothSides.mirrored (h : capOnBothSides a b X Y hs) :
    capOnBothSides b a Y X (mirrorPath hs) := by
  intro u m n hn
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
  apply h v (List.mem_reverse.mp mem) n
  cases side : v.second <;> simpa [Hit.flip,side] using hn

theorem Budget.Box.Sound.mirrored
    (good : (⟨k,a,b,e,f,X,Y,price⟩ : Budget.Box).Sound) :
    (⟨k,b,a,f,e,Y,X,price⟩ : Budget.Box).Sound := by
  intro hs path caps left right
  rw [← Wing.three_mirror hs]
  apply good path.mirrored caps.mirrored
  · rw [Wing.low_mirror]
    exact right
  · rw [← Wing.low_mirror,mirrorPath_twice]
    exact left

theorem Cert.BoxProof.sound (proof : Cert.BoxProof k a b e X Y 0 price) :
    (⟨k,a,b,e,0,X,Y,price⟩ : Budget.Box).Sound :=
  fun path caps left right => proof.bound path caps left.le right (Nat.zero_and _)

end H30
