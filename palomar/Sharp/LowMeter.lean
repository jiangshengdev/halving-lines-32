module

public import Sharp.LowMeterModel
public import Sharp.BoxSymm

@[expose] public section

/-! Relating the low-gate price plane to the actual projection. The score
induction uses no label bounds or distinctness along LowReach: each
forward slice comparison is valid for every tail rank. -/
namespace H30.Cert
open H28.Finite.Rank H30.Finite H30.Wing
variable {F : Board} {c d j h q p x y : Nat} {v w t : List Nat}


namespace LowChecked

theorem move_at (L : LowChecked F) (reach : LowReach c v p q) (live : 0 < c ∨ q = 1) :
    lowMove F c q := by
  intro s t i r len step paid
  have cut := reach.cut_le
  have mode := reach.mode_valid
  by_cases cz : c = 0
  · subst c
    rw [live.resolve_left (by omega)] at paid ⊢
    exact L.center len step paid
  by_cases co : c = 1
  · subst c
    exact L.front.at_le mode.1 len step paid
  obtain ⟨a,rfl⟩ : ∃ i, c = i+2 := ⟨c-2,by omega⟩
  obtain ⟨zero,one,rest⟩ := L.moves.at_le (i:=a) (by omega)
  by_cases qz : q = 0
  · subst q
    exact zero len step paid
  by_cases qo : q = 1
  · subst q
    exact one len step paid
  obtain ⟨j,rfl⟩ : ∃ j, q = j+6 := ⟨q-6,by omega⟩
  exact rest.at_le (i:=j) (by omega) len step paid

theorem crossed (L : LowChecked F) (lo : 0 < c) (hi : c ≤ 5) (endj : j ≤ 11-c)
    (small : h ≤ 5-c) (order : h ≤ j) :
    Slice (11-c) (F c 0) j (F c (lowNext c j)) h := by
  obtain ⟨i,rfl⟩ : ∃ i, c = i+1 := ⟨c-1,by omega⟩
  have block := L.cross.at_le (i:=i) (by omega)
  exact ((All.at_le block endj).at_le (le_min small order))

theorem linked (L : LowChecked F) (cut : c+1 ≤ 5) (mode : q ≤ 1)
    (live : 0 < c ∨ q = 1) : lowLink F c q 5 := by
  by_cases test : c = 0
  · rw [test,live.resolve_left (by omega)]
    exact L.last
  obtain ⟨i,rfl⟩ : ∃ i, c = i+1 := ⟨c-1,by omega⟩
  exact (L.normal.at_le (i:=i) (by omega)).at_le mode

theorem retained (L : LowChecked F) (cut : c+1 ≤ 5) (pos : 0 < c)
    (pending : 6 ≤ q) (upper : q ≤ 12) : lowLink F c q 6 := by
  obtain ⟨i,rfl⟩ : ∃ i, c = i+1 := ⟨c-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, q = j+6 := ⟨q-6,by omega⟩
  exact (L.keep.at_le (i:=i) (by omega)).at_le (by omega)

theorem discharged (L : LowChecked F) (cut : c+1 ≤ 5)
    (pending : 2 ≤ q) (upper : q ≤ 12) (large : 0 < c → 6 ≤ q) :
    lowPay F c q := by
  by_cases test : c = 0
  · obtain ⟨j,rfl⟩ : ∃ j, q = j+2 := ⟨q-2,by omega⟩
    rw [test]
    exact L.payLast.at_le (by omega)
  obtain ⟨i,rfl⟩ : ∃ i, c = i+1 := ⟨c-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, q = j+6 := ⟨q-6,by omega⟩
  exact (L.pay.at_le (i:=i) (by omega)).at_le (by omega)

private theorem push_left {f g : Plane} (cost : p + 36 ≤ rd f (rank v))
    (len : v.length = 11-c) (link : Insert false (11-c) f g (less x v)) :
    p + 36 ≤ rd g (rank (x::v)) := by
  rw [← len] at link
  rw [rank]
  exact cost.trans (Slice.first link (rank_lt _))

theorem read (L : LowChecked F) (reach : LowReach c v p q) (live : 0 < c ∨ q = 1) :
    p + 36 ≤ rd (F c q) (rank v) := by
  induction reach with
  | start =>
    rw [rank_start]
    exact of_decide_eq_true L.start
  | @asc c v w p q j before step cap ih =>
    have offer : Offers (12-c) (F c q) (F c q) (prize false 12 7 [9] c q q) :=
      L.move_at before live
    have pay : prize false 12 7 [9] c q q j = some (gain j) :=
      prize_paid cap (by simp [stepOK])
    have size := before.size
    have hit := offer (by omega : v.length = 12-c) step pay
    have earlier := ih live
    omega
  | @low c y t p x before pos _ order small ih =>
    have size := before.size
    rw [List.length_cons] at size
    have len : t.length = 11-c := by omega
    have endj : less y t ≤ 11-c := len ▸ (show less y t ≤ t.length from List.countP_le_length)
    have sl := L.crossed pos before.cut_le endj small order
    rw [← len] at sl
    have earlier := ih (.inl pos)
    rw [rank] at earlier ⊢
    exact earlier.trans (sl _ (rank_lt t))
  | @normal c v p q x before mode digit ih =>
    have size := before.size
    have link := L.linked before.cut_le mode live
    exact push_left (ih (.inl (Nat.succ_pos _))) (by omega : v.length = 11-c)
      (All.at_le link digit)
  | @keep c v p q x before pos pending upper digit ih =>
    have size := before.size
    have link := L.retained before.cut_le pos pending upper
    exact push_left (ih (.inl (Nat.succ_pos _))) (by omega : v.length = 11-c)
      (All.at_le link digit)
  | @pay c v p q x before pending _ upper large digit ih =>
    have size := before.size
    apply push_left (ih (.inl (Nat.succ_pos _))) (by omega : v.length = 11-c)
    rw [digit]
    exact L.discharged before.cut_le pending upper large

end LowChecked

theorem low_sound (L : LowChecked F) (R : Paid true false 12 7 [9] 0 47 (F 0 1)) :
    Budget.Box.Sound ⟨12,7,7,0,1,[9],[9],47⟩ := by
  apply Budget.Box.Sound.mirrored
  intro hs run pos left right
  obtain ⟨w,p,q,perm,l,r,h⟩ := Wing.pair_low run pos left right
  have front : Meter false 12 36 119 (F 0 1) w p := L.read l (.inr rfl)
  have back := R.read (by decide) r (complement_perm perm)
  have cost := front.meet back perm
  change three hs ≤ 47
  omega

end H30.Cert
