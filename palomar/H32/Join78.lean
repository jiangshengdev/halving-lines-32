module
public import H32.Mask78
public import Sharp.W10_9_8
@[expose] public section

/-! All four score triples in the (9,10,10) case. -/
namespace H30.Dry
open H30.Finite H30.Cert
variable {xs ys zs : List Hit} {L M N near : List Nat}

def join78 (L M N : List Nat) : Bool :=
  L.all fun x =>
    let mf := M.filter fun y => !clash78 [13,14] 9 false true x y
    let nf := N.filter fun z => !clash78 [13,14] 9 false false z x
    mf.all fun y => nf.all fun z => clash78 [13,14] 8 true false y z

theorem fail78 (D : DryCycle78 9 10 10 xs ys zs) (j : join78 L M N = true)
    (hx : mask xs ∈ L) (hy : mask (mirrorPath ys) ∈ M) (hz : mask zs ∈ N) : False := by
  have range : ∀ g ∈ [13,14], 13 ≤ g ∧ g ≤ 15 := by simp
  have eq1 : clash78 [13,14] 8 true false (mask (mirrorPath ys)) (mask zs) = false :=
    clear78 range true false D.first
  have eq2 : clash78 [13,14] 9 false false (mask zs) (mask xs) = false :=
    clear78 range false false D.second
  have eq3 : clash78 [13,14] 9 false true (mask xs) (mask (mirrorPath ys)) = false :=
    clear78 range false true D.third
  have step := List.all_eq_true.mp j _ hx
  have row := List.all_eq_true.mp step _ (List.mem_filter.mpr ⟨hy,by simp [eq3]⟩)
  have bad := List.all_eq_true.mp row _ (List.mem_filter.mpr ⟨hz,by simp [eq2]⟩)
  rw [eq1] at bad
  contradiction

theorem close_ten78 (D : DryCycle78 9 10 10 xs ys zs)
    (maximal : MaskCap 10 9 8 35 p10_9_8) (second : MaskCap 10 9 8 34 near)
    (j : join78 highs p10_9_8 p10_9_8 = true)
    (k : join78 topTags near p10_9_8 = true)
    (l : join78 topTags p10_9_8 near = true) : False := by
  have x := W9_9_9.bound D.left
  have y := W10_9_8.bound D.middle.mirrored
  have z := W10_9_8.bound D.right
  have h := D.high
  rw [weight_mirrored] at y
  by_cases yp : weight ys = 35
  · have my := maximal D.middle.mirrored (by rw [weight_mirrored];exact yp)
    by_cases zp : weight zs = 35
    · have hx : mask xs ∈ highs := by
        by_cases xp : weight xs = 30
        · exact List.mem_append_left _ (Sparse.P9_9_9.top D.left xp)
        · exact List.mem_append_right _ (Sparse.P9_9_9.next D.left (by omega))
      exact fail78 D j hx my (maximal D.right zp)
    · exact fail78 D l (Sparse.P9_9_9.top D.left (by omega)) my (second D.right (by omega))
  · exact fail78 D k (Sparse.P9_9_9.top D.left (by omega))
      (second D.middle.mirrored (by rw [weight_mirrored];omega)) (maximal D.right (by omega))

end H30.Dry
