module

public import Sharp.SortEncode

@[expose] public section

/-! Projection at 30 labels. A single ascending path witnesses every count,
the chronological scripts on both faces, the first free-column caps and
the occupied cells. No restriction on the internal low counts is assumed. -/
namespace H30
noncomputable section
open Finset H30.Finite
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s}
variable {r g t u k : Nat} {x y z v w : α}

open Transfer

structure SharpProfile (A B C : Leg s) (hs : List Hit) : Prop where
  path : Finite.Projection (B.home 12).card (A.home 12).card (C.home 12).card none 0 hs
  center : mid hs = A.inside (B.home 12) 14 + C.inside (B.home 12) 14
  area : three hs = A.area (B.home 12) 12 + C.area (B.home 12) 12
  low_left : faceLow false hs = A.inside (B.home 12) 12
  low_right : faceLow true hs = C.inside (B.home 12) 12
  script_left : faceScript false hs = A.trail (B.home 12) 12 A.len
  script_right : faceScript true hs = C.trail (B.home 12) 12 C.len
  cap_left : ∀ h ∈ hs, h.second = false → ∀ z ∈ spare 12 A B C,
    h.g-h.i ≤ (A.home 12).card + A.prior (spare 12 A B C) 0 z →
      h.i < A.prior (B.home 12) 0 z
  cap_right : ∀ h ∈ hs, h.second = true → ∀ z ∈ spare 12 A B C,
    h.g-h.i ≤ (C.home 12).card + C.rev.prior (spare 12 A B C) 0 z →
      h.i < C.rev.prior (B.home 12) 0 z
  first : ∀ h ∈ hs, h.second = false → band h.g → A.cell (B.home 12) h.g h.i
  second : ∀ h ∈ hs, h.second = true → band h.g → C.cell (B.home 12) h.g h.i

namespace Scene
variable (P : Scene 12 A B C) {h : Hit}
include P

private theorem tag_left (src : A.produced (B.home 12) (A.stamped (B.home 12) false) h) :
    Legal (A.home 12).card (C.home 12).card h ∧ key h ≤ 15 ∧ h.second = false ∧
      (band h.g → A.cell (B.home 12) h.g h.i) ∧
      ∀ z ∈ spare 12 A B C,
        h.g-h.i ≤ (A.home 12).card + A.prior (spare 12 A B C) 0 z →
          h.i < A.prior (B.home 12) 0 z := by
  obtain ⟨t,x,y,e,hx,hy,rfl⟩ := src
  have low := A.depth_ge (t:=t) (U:=B.home 12) (y:=y) P.cap
  have hi := A.depth_le (r:=12) (t:=t) (U:=B.home 12) (y:=y)
  refine ⟨?_,?_,rfl,?_,?_⟩
  · simp only [Legal,Leg.stamped,Bool.false_eq_true,ite_false,Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left _ _,low,hi⟩
  · rw [A.stamp_key]
    exact hi
  · intro b
    exact ⟨t,x,y,e,hx,hy,(A.stamp_agree (side:=false) (B.home_sub _) P.disj e hx hy
      (by have := b.1;omega) b.2).mp rfl,rfl⟩
  · intro z hz q
    simp only [Leg.stamped,Nat.add_sub_cancel] at q
    exact P.spare_threshold e hy hz q

private theorem tag_right (src : C.produced (B.home 12) (C.stamped (B.home 12) true) h) :
    Legal (A.home 12).card (C.home 12).card h ∧ 15 < key h ∧ h.second = true ∧
      (band h.g → C.cell (B.home 12) h.g h.i) ∧
      ∀ z ∈ spare 12 A B C,
        h.g-h.i ≤ (C.home 12).card + C.rev.prior (spare 12 A B C) 0 z →
          h.i < C.rev.prior (B.home 12) 0 z := by
  obtain ⟨t,x,y,e,hx,hy,rfl⟩ := src
  have low := C.depth_ge (t:=t) (U:=B.home 12) (y:=y) P.rot.rot.cap
  have hi := C.depth_le (r:=12) (t:=t) (U:=B.home 12) (y:=y)
  refine ⟨?_,?_,rfl,?_,?_⟩
  · simp only [Legal,Leg.stamped,ite_true,Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left _ _,low,hi⟩
  · rw [C.stamp_key]
    simp only [ite_true]
    omega
  · intro b
    exact ⟨t,x,y,e,hx,hy,(C.stamp_agree (side:=true) (B.home_sub _) P.rot.disj.symm e hx hy
      (by have := b.1;omega) b.2).mp rfl,rfl⟩
  · have eq : spare 12 C.rev B.rev A.rev = spare 12 A B C := by
      rw [spare_dual,spare_rot 12 B C A,spare_rot]
    rw [←eq,← C.stamp_flip e hx hy]
    intro z hz q
    simp only [Leg.stamped,Nat.add_sub_cancel] at q
    exact P.rot.rot.dual.spare_threshold (C.back_step e) hx hz q

private theorem tag_mid (src : B.mirror.produced (B.home 12) (B.mirror.silent (B.home 12)) h) :
    Legal (A.home 12).card (C.home 12).card h ∧ key h = 15 ∧ h.second = false ∧
      (¬band h.g) ∧
      ∀ z ∈ spare 12 A B C,
        (A.home 12).card + A.prior (spare 12 A B C) 0 z < h.g-h.i := by
  obtain ⟨t,x,y,e,hx,_,rfl⟩ := src
  have cap := P.cap
  refine ⟨?_,B.mirror.silent_key,rfl,?_,?_⟩
  · simp only [Legal,Leg.silent,Bool.false_eq_true,ite_false]
    omega
  · exact fun b => (Nat.not_le_of_gt (B.mirror.silent_high e hx)) b.2
  · intro z hz
    have := A.prior_bound hz 0
    have := P.few
    simp only [Leg.silent,Nat.add_sub_cancel]
    omega

/-- A sorted projection preserving the entire ordered filtered band on both
faces, both low counts and the threshold for each initial free position. -/
theorem sorted_profile : ∃ hs, SharpProfile A B C hs := by
  let U := B.home 12
  let lab := A.prior U 0
  let l := A.copyAt U (A.stamped U false) A.len
  let m := B.mirror.copyAt U (B.mirror.silent U) B.mirror.len
  let n := C.copyAt U (C.stamped U true) C.len
  have sub : U ⊆ s := B.home_sub _
  have K := P.toChain
  have L : A.Written U lab (A.stamped U false) sortSafe A.len l :=
    A.copy_written sub lab _ _
      (fun e hx _ => A.prior_lt hx (A.before e (Nat.zero_le _)))
      (fun _ _ _ => rfl)
      (fun e a b f c d h => A.stamp_left sub P.disj P.right e a b f c d h)
  have M : B.mirror.Written U lab (B.mirror.silent U) sortSafe B.mirror.len m :=
    B.mirror.copy_written sub lab _ _
      (fun e hx _ => A.prior_lt hx (K.rise₁ e))
      (fun _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ => sortSafe.of_order (by rw [B.mirror.silent_key,B.mirror.silent_key]))
  have R : C.Written U lab (C.stamped U true) sortSafe C.len n :=
    C.copy_written sub lab _ _
      (fun e hx _ => A.prior_lt hx (K.rise₂ e))
      (fun _ _ _ => rfl)
      (fun e a b f c d h => C.stamp_right sub P.rot.disj.symm P.rot.rot.left e a b f c d h)
  have route : Commute.Walk U.card Hit.i (A.state U lab 0)
      (l ++ m ++ n) (C.state U lab C.len) := by
    have p := L.path
    rw [A.state_join (E:=B.mirror) sub lab (fun _ _ => K.seam₁)] at p
    have q := M.path
    rw [B.mirror.state_join (E:=C) sub lab (fun _ _ => K.seam₂)] at q
    exact (p.append q).append R.path
  have ord : (l ++ m ++ n).Pairwise sortSafe := by
    have l12 : (l ++ m).Pairwise sortSafe := by
      apply List.pairwise_append.mpr
      refine ⟨L.order,M.order,?_⟩
      intro h a j b
      apply sortSafe.of_order
      have := (P.tag_left (L.origin a)).2.1
      have := (P.tag_mid (M.origin b)).2.1
      omega
    refine List.pairwise_append.mpr ⟨l12,R.order,?_⟩
    intro h a j b
    apply sortSafe.of_order
    have := (P.tag_right (R.origin b)).2.1
    rcases List.mem_append.mp a with z|z
    · have := (P.tag_left (L.origin z)).2.1;omega
    · have := (P.tag_mid (M.origin z)).2.1;omega
  obtain ⟨hs,perm,sorted,walk,stable⟩ :=
    route.stable_sort (key:=key) (ord.imp fun a => a.1)
  have src : ∀ h ∈ hs, A.produced U (A.stamped U false) h ∨
      B.mirror.produced U (B.mirror.silent U) h ∨ C.produced U (C.stamped U true) h := by
    intro h hh
    have h0 := perm.mem_iff.mpr hh
    rcases List.mem_append.mp h0 with f|f
    · rcases List.mem_append.mp f with g|g
      · exact .inl (L.origin g)
      · exact .inr (.inl (M.origin g))
    · exact .inr (.inr (R.origin f))
  have legal : ∀ h ∈ hs, Legal (A.home 12).card (C.home 12).card h := by
    intro h mem
    rcases src h mem with a|b|c
    · exact (P.tag_left a).1
    · exact (P.tag_mid b).1
    · exact (P.tag_right c).1
  have a := A.tag_ok sub P.disj L rfl
  have c := C.tag_ok sub P.rot.disj.symm R rfl
  have st (side : Bool) : faceScript side (l++m++n) = faceScript side hs := by
    unfold faceScript
    rw [stable.filter_eq perm Hit.three (ord.imp fun r => r.2) sorted]
  have m0 : mid m = 0 := M.count.trans (B.mirror.silent_zero U)
  have m3 : three m = 0 := B.mirror.silent_three U
  have mlow (side : Bool) : faceLow side m = 0 := B.mirror.silent_low U side
  have blank (side : Bool) : faceScript side m = [] := B.mirror.silent_script U side
  refine ⟨hs,Transfer.project P.rot.cap (A.state_first sub) (K.state_last sub)
    walk sorted legal,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have eq : mid (l++m++n) = mid hs := perm.countP_eq _
    rw [←eq,mid_append,mid_append,a.center,c.center,m0,Nat.add_zero]
  · have eq : three (l++m++n) = three hs := perm.countP_eq _
    rw [←eq,three_append,three_append,a.area,c.area,m3,Nat.add_zero]
  · have eq : faceLow false (l++m++n) = faceLow false hs := perm.countP_eq _
    rw [←eq,faceLow_append,faceLow_append,a.low,c.other _ (by decide),mlow,
      Nat.add_zero]
  · have eq : faceLow true (l++m++n) = faceLow true hs := perm.countP_eq _
    rw [←eq,faceLow_append,faceLow_append,c.low,a.other _ (by decide),mlow,
      Nat.add_zero,Nat.zero_add]
  · rw [←st,faceScript_append,faceScript_append,a.script,c.blank _ (by decide),
      blank,List.append_nil,List.append_nil]
  · rw [←st,faceScript_append,faceScript_append,c.script,a.blank _ (by decide),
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

end Scene
end
end H30
