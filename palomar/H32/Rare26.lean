module
public import H32.RareCount26
@[expose] public section

/-! Verify the exceptional (7,8,11) shape on the actual sorted projection.
The zero run number is merely a tag used to sort by physical shift. -/
namespace H30
noncomputable section
open Finset Chip
open scoped Classical
variable {α : Type}

theorem rare26 : Rare26 α := by
  intro s A B C P size base other few
  let X : Plan26 := ⟨0,0,by decide,fun _ => 0,fun _ => le_rfl,fun _ => le_rfl⟩
  let Z := X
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
  obtain ⟨ys,perm,rec,_⟩ := arrange (B:=Q) (A.state_first sub) (K.state_last sub) route ord legal
  have h := Rate26.scalar26 (B:=Q) size base (by change 32-(C.home 11).card=21;omega) rec
  rw [←perm.countP_eq,←perm.countP_eq,List.countP_append,List.countP_append,
    List.countP_append,List.countP_append] at h
  have lbound := A.tag_quad26 X false sub P.disj
  have rbound := C.tag_quad26 Z true sub P.rot.disj.symm
  have zero := B.mirror.silent_low26 U
  unfold innerLow at few
  unfold internal26
  change A.inside U 11 + C.inside U 11 ≤ 1 at few
  change A.quadArea U 11 + C.quadArea U 11 ≤ 24
  dsimp only [l,m,n] at h
  omega

end
end H30
