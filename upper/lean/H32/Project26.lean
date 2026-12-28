module
public import H32.TagCount26
public import Sharp.DryMasks
@[expose] public section

/-! The projected paths used for the two-window obstruction. True bits in
the masks always refer to actual internal events, whether or not selected. -/
namespace H30
noncomputable section
open Finset Chip H30.Finite
open scoped Classical
variable {α : Type} {s U : Finset α} {A B C : Leg s} {X Y Z : Plan26}
variable {t u g i j : Nat} {x y v w : α}

theorem Chip.tally_add (Q : Board) (xs ys : List Token) :
    Chip.tally Q (xs++ys)=Chip.tally Q xs+Chip.tally Q ys := List.countP_append

theorem Chip.cells_add (Q : Board) (xs ys : List Token) :
    cells Q (xs++ys) = cells Q xs ∪ cells Q ys := by simp [cells]

def Chip.conflict (a x y : Nat) :=
  [13,14].any fun g => (List.range (g-a-1)).any fun j =>
    Dry.bit x false g (j+1) && Dry.bit y true g (g-a-1-j)

structure Group26 (A B C : Leg s) (X Z : Plan26) (m : Nat) : Prop where
  score : Covers (board26 (B.home 11).card (A.home 11).card (C.home 11).card X Z)
    (value26 A B C X Z) m
  left : ∀ g i : Nat, 13 ≤ g → g ≤ 14 → Dry.bit m false g i → A.cell (B.home 11) g i
  right : ∀ g i : Nat, 13 ≤ g → g ≤ 14 → Dry.bit m true g i → C.cell (B.home 11) g i

namespace Task26
variable (P : Task26 A B C X Y Z)
include P

theorem clear26 {l r : Nat} (L : Group26 A B C X Z l) (R : Group26 B C A Y X r) :
    conflict (A.home 11).card l r = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨g,mg,gj⟩ := List.any_eq_true.mp h
  obtain ⟨j,mj,b⟩ := List.any_eq_true.mp gj
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mg
  rw [List.mem_range] at mj
  have lo : 13≤g := by omega
  have hi : g≤14 := by omega
  exact P.conflict26 lo hi (L.left _ _ lo hi a) (R.right _ _ lo hi b) (by omega)

theorem group26 : ∃ m, Group26 A B C X Z m := by
  let U := B.home 11
  let Q := board26 U.card (A.home 11).card (C.home 11).card X Z
  let lab := A.prior U 0
  let l := A.copyAt U (A.tag26 U false X) A.len
  let m := B.mirror.copyAt U (B.mirror.silent26 U) B.mirror.len
  let n := C.copyAt U (C.tag26 U true Z) C.len
  have sub : U ⊆ s := B.home_sub _
  have K := P.toChain
  have L : A.Written26 U lab (A.tag26 U false X) Token.early A.len l :=
    A.copy_written26 sub lab _ _
      (fun e hx _ => A.prior_lt hx (A.before e (Nat.zero_le _)))
      (fun _ _ _ => rfl)
      (fun e a b f c d h => A.tag26_left X sub P.disj P.right e a b f c d h)
  have M : B.mirror.Written26 U lab (B.mirror.silent26 U) Token.early B.mirror.len m :=
    B.mirror.copy_written26 sub lab _ _
      (fun e hx _ => A.prior_lt hx (K.rise₁ e))
      (fun _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ => ⟨fun h => False.elim ((lt_irrefl 15) h),fun a =>
        False.elim (B.mirror.silent26_inactive U _ _ a)⟩)
  have R : C.Written26 U lab (C.tag26 U true Z) Token.early C.len n :=
    C.copy_written26 sub lab _ _
      (fun e hx _ => A.prior_lt hx (K.rise₂ e))
      (fun _ _ _ => rfl)
      (fun e a b f c d h => C.tag26_right Z sub P.rot.disj.symm P.rot.rot.left e a b f c d h)
  have route : Commute.Walk U.card Token.i (A.state U lab 0)
      (l ++ m ++ n) (C.state U lab C.len) := by
    have p := L.path
    rw [A.state_join (E:=B.mirror) sub lab (fun _ _ => K.seam₁)] at p
    have q := M.path
    rw [B.mirror.state_join (E:=C) sub lab (fun _ _ => K.seam₂)] at q
    exact (p.append q).append R.path
  have ca := P.cap
  have cc := P.rot.rot.cap
  have left (h : Token) (a : h ∈ l) :
      Token.valid Q h ∧ h.c≤14 ∧ second h.c=false ∧
      (live h → A.cell U (depth h.c+h.i) h.i) := by
    obtain ⟨t,x,y,_,e,hx,hy,rfl⟩ := L.source h a
    have bound := A.depth_le (r:=11) (t:=t) (U:=U) (y:=y)
    have low := A.depth_ge (t:=t) (U:=U) (y:=y) ca
    refine ⟨⟨low,?_,?_⟩,bound,A.tag26_side X false,?_⟩
    · change A.depth 11 U t y < 32-(C.home 11).card
      omega
    · intro _
      change X.f t ≤ if 15 < A.depth 11 U t y then Z.r else X.r
      rw [ite_eq_right (by omega)]
      exact X.cap t
    · intro ht
      obtain ⟨lo,hi⟩ := of_decide_eq_true ht
      exact ⟨t,x,y,e,hx,hy,(A.tag26_agree X false sub P.disj e hx hy lo hi).mp rfl,rfl⟩
  have right (h : Token) (a : h ∈ n) :
      Token.valid Q h ∧ 16<h.c ∧ second h.c=true ∧
      (live h → C.cell U (depth h.c+h.i) h.i) := by
    obtain ⟨t,x,y,_,e,hx,hy,rfl⟩ := R.source h a
    have bound := C.depth_le (r:=11) (t:=t) (U:=U) (y:=y)
    have low := C.depth_ge (t:=t) (U:=U) (y:=y) cc
    refine ⟨⟨?_,?_,?_⟩,?_,C.tag26_side Z true,?_⟩
    · change (A.home 11).card ≤ 31-C.depth 11 U t y
      omega
    · change 31-C.depth 11 U t y < 32-(C.home 11).card
      omega
    · intro _
      change Z.f t ≤ if 15 < 31-C.depth 11 U t y then Z.r else X.r
      rw [ite_eq_left (by omega)]
      exact Z.cap t
    · change 16 < 31-C.depth 11 U t y
      omega
    · intro ht
      obtain ⟨lo,hi⟩ := of_decide_eq_true ht
      exact ⟨t,x,y,e,hx,hy,(C.tag26_agree Z true sub P.rot.disj.symm e hx hy lo hi).mp rfl,rfl⟩
  have mid (h : Token) (a : h ∈ m) : Token.valid Q h ∧ h.c=15 ∧ ¬live h := by
    obtain ⟨t,x,y,_,_,_,_,rfl⟩ := M.source h a
    have no := B.mirror.silent26_inactive U t y
    exact ⟨⟨show (A.home 11).card ≤ 15 by omega,
      show 15 < 32-(C.home 11).card by omega,fun h => (no h).elim⟩,rfl,no⟩
  have ord : (l ++ m ++ n).Pairwise Token.early := by
    have l12 : (l ++ m).Pairwise Token.early := by
      apply List.pairwise_append.mpr
      refine ⟨L.order,M.order,?_⟩
      intro h a j b
      have := (left h a).2.1
      have := (mid j b).2.1
      exact ⟨fun inv => by omega,fun _ e => ((mid j b).2.2 e).elim⟩
    refine List.pairwise_append.mpr ⟨l12,R.order,?_⟩
    intro h a j b
    have := (right j b).2.1
    rcases List.mem_append.mp a with z|z
    · have := (left h z).2.1
      exact ⟨fun inv => by omega,fun _ _ => ⟨by omega,
        fun eq => by rw [(left h z).2.2.1,(right j b).2.2.1] at eq;contradiction⟩⟩
    · have := (mid h z).2.1
      exact ⟨fun inv => by omega,fun e => ((mid h z).2.2 e).elim⟩
  have legal (h : Token) (mem : h ∈ l++m++n) : Token.valid Q h := by
    simp only [List.mem_append] at mem
    rcases mem with (a|b)|c
    · exact (left h a).1
    · exact (mid h b).1
    · exact (right h c).1
  have weight : value26 A B C X Z ≤ 2*Chip.tally Q (l++m++n) - (cells Q (l++m++n)).card := by
    obtain ⟨f,fc⟩ := A.tag26_count X false Q rfl sub P.disj
    obtain ⟨g,gc⟩ := C.tag26_count Z true Q rfl sub P.rot.disj.symm
    obtain ⟨z,zc⟩ := B.mirror.silent26_count U Q
    unfold l m n
    rw [Chip.tally_add,Chip.tally_add,Chip.cells_add,Chip.cells_add,f,g,z,fc,gc,zc,union_empty,Nat.add_zero]
    apply Nat.sub_le_sub_left
    exact le_trans (card_union_le _ _) (Nat.add_le_add card_image_le card_image_le)
  refine ⟨code (l++m++n),arranged (B:=Q) (A.state_first sub) (K.state_last sub) route ord legal weight,?_,?_⟩
  all_goals
    intro g i _ _ bit
    have h := Dry.bit_hit bit
    change _ ∈ events (l++m++n) at h
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
    obtain ⟨ht,act⟩ := List.mem_filter.mp ht
    simp only [realHit,Hit.mk.injEq] at eq
    simp only [List.mem_append] at ht
    rcases ht with (a|b)|c
    · have s := (left t a).2.2.1
      first | exact (by rw [←eq.2.1,←eq.2.2];exact (left t a).2.2.2 act)
            | exact (by have := eq.1;rw [s] at this;contradiction)
    · exact ((mid t b).2.2 act).elim
    · have s := (right t c).2.2.1
      first | exact (by rw [←eq.2.1,←eq.2.2];exact (right t c).2.2.2 act)
            | exact (by have := eq.1;rw [s] at this;contradiction)

end Task26
end
end H30
