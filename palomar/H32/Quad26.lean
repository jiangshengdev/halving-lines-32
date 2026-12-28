module
public import H32.Layer26
@[expose] public section

/-! Four central heights in the second restriction. The row argument
is the width-four version of Sharp.RowPartner and Sharp.Row. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}
variable {D : Leg s} {U : Finset α}
variable {M N : Finset (α × α)} {S T : Nat}

def quad (r g : Nat) := r+1 ≤ g ∧ g ≤ r+4

namespace Leg
variable (D) (F : Nat → Prop)

def quadArea (U : Finset α) (r : Nat) := D.internal U (quad r)

@[simp] theorem quadArea_rev (U : Finset α) (r : Nat) :
    D.rev.quadArea U r = D.quadArea U r := D.internal_rev _ _

theorem quad_card (r : Nat) (P : α → α → Prop) :
    D.mass (fun x y g => P x y ∧ quad r g) =
      D.mass (fun x y g => P x y ∧ g=r+1) + D.mass (fun x y g => P x y ∧ g=r+2) +
        D.mass (fun x y g => P x y ∧ g=r+3) + D.mass (fun x y g => P x y ∧ g=r+4) := by
  unfold mass
  rw [← span.add (Nat.zero_le _),← span.add (Nat.zero_le _),← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  by_cases h : ∃ x y, D.step t x y
  · obtain ⟨x,y,e⟩ := h
    simp only [D.atom_step e]
    by_cases p : P x y
    · simp only [p,true_and,quad,hit]
      split <;> split <;> split <;> split <;> split <;> omega
    · simp [p,hit]
  · simp only [D.atom_idle h,Nat.add_zero]

theorem quadArea_eq (U : Finset α) (r : Nat) : D.quadArea U r =
    D.inside U (r+1) + D.inside U (r+2) + D.inside U (r+3) + D.inside U (r+4) := by
  simpa only [quadArea,inside,internal,and_assoc] using D.quad_card r (fun x y => x ∈ U ∧ y ∈ U)

theorem row_cap_quad (window : ∀ g, F g → r < g ∧ g ≤ r+4) (sub : U ⊆ s) (out : Outward D U) (x : α) :
    ((D.swaps U F).filter fun p => p.1=x).card ≤ 4 + D.inside U r := by
  let hasHit := fun y => x ∈ U ∧ ∃ i, D.step i x y ∧ F (D.rank i y)
  let S := U.filter hasHit
  rw [← row_image,D.partners_wide F]
  change S.card ≤ _
  by_cases ne : S.Nonempty
  · let Q := fun t => ∃ y ∈ S, D.step t x y ∧ F (D.rank t y)
    obtain ⟨y,hy⟩ := ne
    obtain ⟨hx,i,e,bi⟩ := (mem_filter.mp hy).2
    obtain ⟨t,⟨v,hv,d,bt⟩,last⟩ :=
      lastHit Q D.len ⟨i,y,hy,e,bi⟩ (fun _ ⟨_,_,a,_⟩ => a.1.le)
    let low := fun z => D.rank t z < r
    have charge : S.filter low ⊆ (D.swaps U (fun g => g=r)).image Prod.snd := by
      intro z hz
      obtain ⟨m,below⟩ := mem_filter.mp hz
      obtain ⟨zu,_,j,ez,bj⟩ := mem_filter.mp m
      have jt := last j ⟨z,m,ez,bj⟩
      obtain ⟨u,w,st,gate⟩ := D.enter jt d.1.le (show r ≤ D.rank j z by
        have := window _ bj;omega) below
      exact mem_image.mpr ⟨(w,z),D.mem_swaps.mpr ⟨out st zu,zu,u,st,gate⟩,rfl⟩
    have small : (S.filter low).card ≤ D.inside U r :=
      (card_le_card charge).trans (card_image_le.trans (D.internal_card U _).ge)
    let R := S.filter (fun z => ¬low z)
    have inj : Set.InjOn (D.rank t) ↑R :=
      fun _ m _ n => D.rank_inj t (sub (mem_filter.mp (mem_filter.mp m).1).1)
        (sub (mem_filter.mp (mem_filter.mp n).1).1)
    have incl : R.image (D.rank t) ⊆ {r,r+1,r+2,D.rank t v} := by
      intro n hr
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
      obtain ⟨m,hi⟩ := mem_filter.mp hz
      obtain ⟨_,_,j,ez,bj⟩ := mem_filter.mp m
      have jt := last j ⟨z,m,ez,bj⟩
      simp only [mem_insert,mem_singleton]
      rcases lt_or_eq_of_le jt with a|a
      · have := D.rank_lt (D.after ez a d.1.le)
        have := (D.exchange d).1
        unfold low at hi
        have := window _ bt
        omega
      · subst j
        exact .inr (.inr (.inr (congrArg _ (D.single ez d).2)))
    have large : R.card ≤ 4 := by
      rw [← card_image_of_injOn inj]
      apply (card_le_card incl).trans
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))))
    have split : (S.filter low).card + R.card = S.card :=
      card_filter_add_card_filter_not low
    omega
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty];omega

end Leg

namespace Share
variable (h : Share D U M N)
include h

theorem charge_quad (sub : U ⊆ s) (o : Outward D U)
    (allow : 4 + D.inside U r + (U.card-(S+1)) ≤ T)
    (prior : ∀ y ∈ U, ∀ t, t ≤ D.len → quad r (D.rank t y) → D.prior U t y ≤ S) :
    D.quadArea U r + (∑ x ∈ U, (Rows.row M x - T)) + Lengths.pairs (U.card-S) ≤
    M.card + (∑ y ∈ U, (Rows.row N y - S)) := by
  have hT : 4 + D.inside U r + (U.filter fun y => S < D.prior U 0 y).card ≤ T := by
    rw [D.prior_high sub]; exact allow
  have columns : ∀ y ∈ U,
      Rows.col (D.swaps U (quad r)) y + min S (Rows.row N y) ≤ S + 0 := by
    intro y hy
    rcases h.col_witness_wide (quad r) y with no|⟨t,x,e,g,n⟩
    · omega
    have := n.trans (prior y hy t e.1.le g)
    omega
  have p := Rows.bound U M (D.swaps U (quad r)) (Rows.row N) (D.prior U 0)
    (fun _ => 0) (4+D.inside U r) T S h.sub (h.covers_wide (quad r))
    h.partition (fun x _ => D.row_cap_quad (quad r) (fun _ g => g) sub o x) columns hT
  rw [D.prior_sum sub,← D.internal_card] at p
  simpa only [Leg.quadArea,sum_const_zero,Nat.add_zero] using p

end Share

def internal26 (A B C : Leg s) (r : Nat) :=
  A.quadArea (B.home r) r + C.quadArea (B.home r) r

namespace Layer26
variable (P : Layer26 r A B C)
include P

theorem side_quad (h : Share A (B.home r) M N)
    (allow : 4 + A.inside (B.home r) r + ((B.home r).card-(S+1)) ≤ T)
    (cap : r+4-(A.home r).card ≤ S) :
    A.quadArea (B.home r) r + (∑ x ∈ B.home r, (Rows.row M x - T)) +
      Lengths.pairs ((B.home r).card-S) ≤
    M.card + (∑ y ∈ B.home r, (Rows.row N y - S)) := by
  apply h.charge_quad (B.home_sub r) P.right allow
  intro y hy t ht g
  obtain ⟨lo,hi⟩ := g
  have := P.balance (show r ≤ A.rank t y by omega) hi ht
  rw [A.prior_eq (B.home_sub r) (B.home_sub r hy)]
  omega

theorem row_quad (zero : used r A B C = 0) :
    internal26 A B C r +
      Lengths.pairs ((B.home r).card-(r+4-(A.home r).card)) +
      Lengths.pairs ((B.home r).card-(r+4-(C.home r).card)) ≤
    Lengths.pairs (B.home r).card := by
  obtain ⟨M,N,h,k⟩ := P.toChain.assign (B.home r)
  have := P.cap
  have := P.rot.rot.cap
  have := P.population
  unfold used innerLow at zero
  have first := P.side_quad (S:=r+4-(A.home r).card) (T:=r+4-(C.home r).card)
    h (by omega) le_rfl
  have second := P.rot.rot.dual.side_quad (T:=r+4-(A.home r).card) (S:=r+4-(C.home r).card)
    k (by simp only [Leg.rev_home,Leg.inside_rev]; omega) (by rw [Leg.rev_home])
  simp only [Leg.rev_home,Leg.quadArea_rev] at second
  have total := h.total (B.home_sub r)
  unfold internal26
  omega

end Layer26
end
end H30
