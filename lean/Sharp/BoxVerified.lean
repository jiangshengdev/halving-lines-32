module

public import Sharp.BoxSymm
public import Sharp.BoxK8
public import Sharp.BoxK9
public import Sharp.BoxK10

@[expose] public section

/-! All 37 listed rectangles of sizes through ten, in their original order.
The left side of each reflected check concerns the right side of its row. -/
namespace H30.Cert

private inductive BoxList : List Budget.Box → Prop where
  | nil : BoxList []
  | cons {w ws} (first : Budget.Box.Sound w) (tail : BoxList ws) : BoxList (w::ws)

private theorem BoxList.all {ws : List Budget.Box} (ok : BoxList ws) :
    ∀ w ∈ ws, w.Sound := by
  induction ok with
  | nil => simp
  | cons first _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact first
    · exact ih z h

private theorem listed : BoxList (Budget.boxes.filter fun w => decide (w.k ≤ 10)) :=
  .cons BoxK8.cert0.sound (
  .cons BoxK8.cert1.sound (
  .cons BoxK8.cert2.sound (
  .cons BoxK8.cert3.sound (
  .cons BoxK8.cert4.sound (
  .cons BoxK8.cert5.sound (
  .cons BoxK8.cert6.sound (
  .cons BoxK8.cert7.sound (
  .cons BoxK8.cert8.sound (
  .cons BoxK8.cert9.sound (
  .cons BoxK8.cert10.sound (
  .cons BoxK8.cert11.sound (
  .cons BoxK8.cert12.sound (
  .cons BoxK8.cert13.sound (
  .cons BoxK8.cert14.sound (
  .cons (Budget.Box.Sound.mirrored BoxK8.cert15.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK8.cert16.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK8.cert17.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK8.cert18.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK8.cert19.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK9.cert20.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK9.cert21.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK9.cert22.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK9.cert23.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK9.cert24.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK9.cert25.sound) (
  .cons BoxK9.cert26.sound (
  .cons BoxK9.cert27.sound (
  .cons BoxK9.cert28.sound (
  .cons BoxK9.cert29.sound (
  .cons BoxK9.cert30.sound (
  .cons BoxK9.cert31.sound (
  .cons (Budget.Box.Sound.mirrored BoxK10.cert32.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK10.cert33.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK10.cert34.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK10.cert35.sound) (
  .cons (Budget.Box.Sound.mirrored BoxK10.cert36.sound) (.nil)))))))))))))))))))))))))))))))))))))

theorem small_boxes : ∀ w ∈ Budget.boxes, w.k ≤ 10 → w.Sound :=
  fun w mem lim => listed.all w (List.mem_filter.mpr ⟨mem,decide_eq_true lim⟩)

end H30.Cert
