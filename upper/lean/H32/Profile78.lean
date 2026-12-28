module

public import H32.Encode78

@[expose] public section

/-! Projection at 32 labels, adapted from Sharp.SortProfile. A single ascending path witnesses every count,
the chronological scripts on both faces, the first free-column caps and
the occupied cells. No restriction on the internal low counts is assumed. -/
namespace H30
noncomputable section
open Finset H30.Finite
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s}
variable {r g t u k : Nat} {x y z v w : α}

open Transfer78

structure SharpProfile78 (A B C : Leg s) (hs : List Hit) : Prop where
  path : Finite.Projection (B.home 13).card (A.home 13).card (C.home 13).card none 0 hs
  center : middle78 hs = A.inside (B.home 13) 15 + C.inside (B.home 13) 15
  area : three78 hs = A.area (B.home 13) 13 + C.area (B.home 13) 13
  low_left : faceLow78 false hs = A.inside (B.home 13) 13
  low_right : faceLow78 true hs = C.inside (B.home 13) 13
  script_left : faceScript78 false hs = A.trail (B.home 13) 13 A.len
  script_right : faceScript78 true hs = C.trail (B.home 13) 13 C.len
  cap_left : ∀ h ∈ hs, h.second = false → ∀ z ∈ spare 13 A B C,
    h.g-h.i ≤ (A.home 13).card + A.prior (spare 13 A B C) 0 z →
      h.i < A.prior (B.home 13) 0 z
  cap_right : ∀ h ∈ hs, h.second = true → ∀ z ∈ spare 13 A B C,
    h.g-h.i ≤ (C.home 13).card + C.rev.prior (spare 13 A B C) 0 z →
      h.i < C.rev.prior (B.home 13) 0 z
  first : ∀ h ∈ hs, h.second = false → wide 13 h.g → A.cell (B.home 13) h.g h.i
  second : ∀ h ∈ hs, h.second = true → wide 13 h.g → C.cell (B.home 13) h.g h.i

namespace Frame78
variable (P : Frame78 13 A B C) {h : Hit}
include P

private theorem tag_left (src : A.produced (B.home 13) (A.stamped78 (B.home 13) false) h) :
    Legal (A.home 13).card (C.home 13).card h ∧ key h ≤ 16 ∧ h.second = false ∧
      (wide 13 h.g → A.cell (B.home 13) h.g h.i) ∧
      ∀ z ∈ spare 13 A B C,
        h.g-h.i ≤ (A.home 13).card + A.prior (spare 13 A B C) 0 z →
          h.i < A.prior (B.home 13) 0 z := by
  obtain ⟨t,x,y,e,hx,hy,rfl⟩ := src
  have low := A.depth_ge (t:=t) (U:=B.home 13) (y:=y) P.cap
  have hi := A.depth_le (r:=13) (t:=t) (U:=B.home 13) (y:=y)
  refine ⟨?_,?_,rfl,?_,?_⟩
  · simp only [Legal,Leg.stamped78,Bool.false_eq_true,ite_false,Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left _ _,low,hi⟩
  · rw [A.stamp_key78]
    exact hi
  · intro b
    exact ⟨t,x,y,e,hx,hy,(A.stamp_agree78 (side:=false) (B.home_sub _) P.disj e hx hy
      (by have := b.1;omega) b.2).mp rfl,rfl⟩
  · intro z hz q
    simp only [Leg.stamped78,Nat.add_sub_cancel] at q
    exact P.spare_threshold e hy hz q

private theorem tag_right (src : C.produced (B.home 13) (C.stamped78 (B.home 13) true) h) :
    Legal (A.home 13).card (C.home 13).card h ∧ 16 < key h ∧ h.second = true ∧
      (wide 13 h.g → C.cell (B.home 13) h.g h.i) ∧
      ∀ z ∈ spare 13 A B C,
        h.g-h.i ≤ (C.home 13).card + C.rev.prior (spare 13 A B C) 0 z →
          h.i < C.rev.prior (B.home 13) 0 z := by
  obtain ⟨t,x,y,e,hx,hy,rfl⟩ := src
  have low := C.depth_ge (t:=t) (U:=B.home 13) (y:=y) P.rot.rot.cap
  have hi := C.depth_le (r:=13) (t:=t) (U:=B.home 13) (y:=y)
  refine ⟨?_,?_,rfl,?_,?_⟩
  · simp only [Legal,Leg.stamped78,ite_true,Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left _ _,low,hi⟩
  · rw [C.stamp_key78]
    simp only [ite_true]
    omega
  · intro b
    exact ⟨t,x,y,e,hx,hy,(C.stamp_agree78 (side:=true) (B.home_sub _) P.rot.disj.symm e hx hy
      (by have := b.1;omega) b.2).mp rfl,rfl⟩
  · have eq : spare 13 C.rev B.rev A.rev = spare 13 A B C := by
      rw [spare_dual,spare_rot 13 B C A,spare_rot]
    rw [←eq,← C.stamp_flip78 e hx hy]
    intro z hz q
    simp only [Leg.stamped78,Nat.add_sub_cancel] at q
    exact P.rot.rot.dual.spare_threshold (C.back_step e) hx hz q

private theorem tag_mid (src : B.mirror.produced (B.home 13) (B.mirror.silent78 (B.home 13)) h) :
    Legal (A.home 13).card (C.home 13).card h ∧ key h = 16 ∧ h.second = false ∧
      (¬wide 13 h.g) ∧
      ∀ z ∈ spare 13 A B C,
        (A.home 13).card + A.prior (spare 13 A B C) 0 z < h.g-h.i := by
  obtain ⟨t,x,y,e,hx,_,rfl⟩ := src
  have cap := P.cap
  refine ⟨?_,B.mirror.silent_key78,rfl,?_,?_⟩
  · simp only [Legal,Leg.silent78,Bool.false_eq_true,ite_false]
    omega
  · exact fun b => (Nat.not_le_of_gt (B.mirror.silent_high78 e hx)) b.2
  · intro z hz
    have := A.prior_bound hz 0
    have := P.few
    simp only [Leg.silent78,Nat.add_sub_cancel]
    omega

/-- A sorted projection preserving the entire ordered filtered band on both
faces, both low counts and the threshold for each initial free position. -/
theorem sorted_profile78 : ∃ hs, SharpProfile78 A B C hs := by
  let U := B.home 13
  let lab := A.prior U 0
  let l := A.copyAt U (A.stamped78 U false) A.len
  let m := B.mirror.copyAt U (B.mirror.silent78 U) B.mirror.len
  let n := C.copyAt U (C.stamped78 U true) C.len
  have sub : U ⊆ s := B.home_sub _
  have K := P.toChain
  have L : A.Written U lab (A.stamped78 U false) sortSafe78 A.len l :=
    A.copy_written sub lab _ _
      (fun e hx _ => A.prior_lt hx (A.before e (Nat.zero_le _)))
      (fun _ _ _ => rfl)
      (fun e a b f c d h => A.stamp_left78 sub P.disj P.right e a b f c d h)
  have M : B.mirror.Written U lab (B.mirror.silent78 U) sortSafe78 B.mirror.len m :=
    B.mirror.copy_written sub lab _ _
      (fun e hx _ => A.prior_lt hx (K.rise₁ e))
      (fun _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ => sortSafe78.of_order (by rw [B.mirror.silent_key78,B.mirror.silent_key78]))
  have R : C.Written U lab (C.stamped78 U true) sortSafe78 C.len n :=
    C.copy_written sub lab _ _
      (fun e hx _ => A.prior_lt hx (K.rise₂ e))
      (fun _ _ _ => rfl)
      (fun e a b f c d h => C.stamp_right78 sub P.rot.disj.symm P.rot.rot.left e a b f c d h)
  have route : Commute.Walk U.card Hit.i (A.state U lab 0)
      (l ++ m ++ n) (C.state U lab C.len) := by
    have p := L.path
    rw [A.state_join (E:=B.mirror) sub lab (fun _ _ => K.seam₁)] at p
    have q := M.path
    rw [B.mirror.state_join (E:=C) sub lab (fun _ _ => K.seam₂)] at q
    exact (p.append q).append R.path
  have ord : (l ++ m ++ n).Pairwise sortSafe78 := by
    have l12 : (l ++ m).Pairwise sortSafe78 := by
      apply List.pairwise_append.mpr
      refine ⟨L.order,M.order,?_⟩
      intro h a j b
      apply sortSafe78.of_order
      have := (P.tag_left (L.origin a)).2.1
      have := (P.tag_mid (M.origin b)).2.1
      omega
    refine List.pairwise_append.mpr ⟨l12,R.order,?_⟩
    intro h a j b
    apply sortSafe78.of_order
    have := (P.tag_right (R.origin b)).2.1
    rcases List.mem_append.mp a with z|z
    · have := (P.tag_left (L.origin z)).2.1;omega
    · have := (P.tag_mid (M.origin z)).2.1;omega
  obtain ⟨hs,perm,sorted,walk,stable⟩ :=
    route.stable_sort (key:=key) (ord.imp fun a => a.1)
  have src : ∀ h ∈ hs, A.produced U (A.stamped78 U false) h ∨
      B.mirror.produced U (B.mirror.silent78 U) h ∨ C.produced U (C.stamped78 U true) h := by
    intro h hh
    have h0 := perm.mem_iff.mpr hh
    rcases List.mem_append.mp h0 with f|f
    · rcases List.mem_append.mp f with g|g
      · exact .inl (L.origin g)
      · exact .inr (.inl (M.origin g))
    · exact .inr (.inr (R.origin f))
  have legal : ∀ h ∈ hs, Legal (A.home 13).card (C.home 13).card h := by
    intro h mem
    rcases src h mem with a|b|c
    · exact (P.tag_left a).1
    · exact (P.tag_mid b).1
    · exact (P.tag_right c).1
  have a := A.tag_ok78 sub P.disj L rfl
  have c := C.tag_ok78 sub P.rot.disj.symm R rfl
  have st (side : Bool) : faceScript78 side (l++m++n) = faceScript78 side hs := by
    unfold faceScript78
    rw [stable.filter_eq perm Hit.three78 (ord.imp fun r => r.2) sorted]
  have m0 : middle78 m = 0 := B.mirror.silent_zero78 U
  have m3 : three78 m = 0 := B.mirror.silent_three78 U
  have mlow (side : Bool) : faceLow78 side m = 0 := B.mirror.silent_low78 U side
  have blank (side : Bool) : faceScript78 side m = [] := B.mirror.silent_script78 U side
  refine ⟨hs,Transfer78.project P.rot.cap (A.state_first sub) (K.state_last sub)
    walk sorted legal,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have eq : middle78 (l++m++n) = middle78 hs := perm.countP_eq _
    rw [←eq,middle78_append,middle78_append,a.center,c.center,m0,Nat.add_zero]
  · have eq : three78 (l++m++n) = three78 hs := perm.countP_eq _
    rw [←eq,three_append78,three_append78,a.area,c.area,m3,Nat.add_zero]
  · have eq : faceLow78 false (l++m++n) = faceLow78 false hs := perm.countP_eq _
    rw [←eq,faceLow_append78,faceLow_append78,a.low,c.other _ (by decide),mlow,
      Nat.add_zero]
  · have eq : faceLow78 true (l++m++n) = faceLow78 true hs := perm.countP_eq _
    rw [←eq,faceLow_append78,faceLow_append78,c.low,a.other _ (by decide),mlow,
      Nat.add_zero,Nat.zero_add]
  · rw [←st,faceScript_append78,faceScript_append78,a.script,c.blank _ (by decide),
      blank,List.append_nil,List.append_nil]
  · rw [←st,faceScript_append78,faceScript_append78,c.script,a.blank _ (by decide),
      blank,List.append_nil,List.nil_append]
  · intro h mem side z hz le
    rcases src h mem with l'|m'|n'
    · exact (P.tag_left l').2.2.2.2 z hz le
    · exact (Nat.not_lt_of_ge le ((P.tag_mid m').2.2.2.2 z hz)).elim
    · exact (Bool.false_ne_true (side.symm.trans (P.tag_right n').2.2.1)).elim
  · intro h mem side z hz le
    rcases src h mem with l'|m'|n'
    · exact (Bool.false_ne_true ((P.tag_left l').2.2.1.symm.trans side)).elim
    · exact (Bool.false_ne_true ((P.tag_mid m').2.2.1.symm.trans side)).elim
    · exact (P.tag_right n').2.2.2.2 z hz le
  · intro h mem side hit
    rcases src h mem with l'|m'|n'
    · exact (P.tag_left l').2.2.2.1 hit
    · exact ((P.tag_mid m').2.2.2.1 hit).elim
    · exact (Bool.false_ne_true (side.symm.trans (P.tag_right n').2.2.1)).elim
  · intro h mem side hit
    rcases src h mem with l'|m'|n'
    · exact (Bool.false_ne_true ((P.tag_left l').2.2.1.symm.trans side)).elim
    · exact ((P.tag_mid m').2.2.2.1 hit).elim
    · exact (P.tag_right n').2.2.2.1 hit

end Frame78
end
end H30
