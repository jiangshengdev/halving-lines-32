module
public import H32.Quad26
@[expose] public section

/-! Exact size and internal totals when the 29-label shallow recursion
has no slack. All three rotations are retained. -/
namespace H30
open Lengths

def bill26 (k a b : Nat) :=
  pairs k - (pairs (k-(15-a)) + pairs (k-(15-b)))

def good26 (k a b : Nat) : Prop := k=8 ∧ a=9 ∧ b=9

instance (k a b : Nat) : Decidable (good26 k a b) := by unfold good26; infer_instance

def prize26 (k : Nat) := if k=8 then 26 else 32

theorem sizes26 :
    ((List.range 12).all fun a => (List.range 12).all fun b =>
      (List.range 12).all fun c => decide (
       a+b+c=26 → 90 ≤ bill26 a c b + bill26 b a c + bill26 c b a →
       (good26 a b c ∨ good26 b c a ∨ good26 c a b) ∧
       bill26 a c b = prize26 a ∧ bill26 b a c = prize26 b ∧ bill26 c b a = prize26 c ∧
       prize26 a + prize26 b + prize26 c = 90)) = true := by
  decide +kernel

noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

namespace Layer26
variable (P : Layer26 11 A B C)
include P

theorem split26 (empty : (spare 11 A B C).card=0) (k : Nat) (lo : 11 ≤ k) (hi : k ≤ 15) :
    A.gate k + (A.home 11).card =
      k + A.inside (B.home 11) k + A.inside (C.home 11) k := by
  have d := P.drop lo hi
  have e := P.split_gate lo
  rw [card_eq_zero.mp empty] at d e
  simp only [Leg.front,filter_empty,card_empty,sum_empty] at d e
  omega

theorem four26 (empty : (spare 11 A B C).card=0) :
    A.gate 12 + A.gate 13 + A.gate 14 + A.gate 15 + 4*(A.home 11).card =
      54 + A.quadArea (B.home 11) 11 + A.quadArea (C.home 11) 11 := by
  have := P.split26 empty 12 (by decide) (by decide)
  have := P.split26 empty 13 (by decide) (by decide)
  have := P.split26 empty 14 (by decide) (by decide)
  have := P.split26 empty 15 (by decide) (by decide)
  simp only [Leg.quadArea_eq,Nat.reduceAdd]
  omega

theorem gross26 (empty : (spare 11 A B C).card=0) :
    fourVol A B C 11 =
      58 + internal26 C A B 11 + internal26 A B C 11 + internal26 B C A 11 := by
  have := P.population
  have := P.four26 empty
  have := P.rot.four26 (by rw [spare_rot];exact empty)
  have := P.rot.rot.four26 (by rw [spare_rot,spare_rot];exact empty)
  simp only [fourVol,total3,Nat.reduceAdd,internal26]
  omega

theorem bill_bound26 (zero : used 11 A B C = 0) :
    internal26 A B C 11 ≤ bill26 (B.home 11).card (A.home 11).card (C.home 11).card := by
  have h := P.row_quad zero
  simp only [Nat.reduceAdd] at h
  unfold bill26
  omega

theorem shape26 (low : total3 A B C 11 ≤ 7) (big : 148 ≤ fourVol A B C 11) :
    let a := (A.home 11).card
    let b := (B.home 11).card
    let c := (C.home 11).card
    (spare 11 A B C).card = 0 ∧ used 11 A B C = 0 ∧
    (good26 a b c ∨ good26 b c a ∨ good26 c a b) ∧
    internal26 C A B 11 = prize26 a ∧ internal26 A B C 11 = prize26 b ∧
    internal26 B C A 11 = prize26 c := by
  dsimp only
  obtain ⟨e,z⟩ := P.empty26 (by omega)
  have h := P.gross26 e
  have x := P.rot.rot.bill_bound26 (by unfold used at z ⊢;omega)
  have y := P.bill_bound26 z
  have w := P.rot.bill_bound26 (by unfold used at z ⊢;omega)
  have tot : (A.home 11).card + (B.home 11).card + (C.home 11).card = 26 := by
    have := P.population
    omega
  have lim (X : Leg s) (cap : (X.home 11).card ≤ 11) :
      (X.home 11).card ∈ List.range 12 := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sizes26
    _ (lim A P.cap)) _ (lim B P.rot.cap)) _ (lim C P.rot.rot.cap)
  obtain ⟨shape,a,b,c,sum⟩ := of_decide_eq_true ok tot (by omega)
  exact ⟨e,z,shape,by omega,by omega,by omega⟩

end Layer26

theorem Trim.shape26 {w : Sweep s} (T : Trim w) (n : s.card = 29) (exactQ : w.shallow 11 ≤ 246) :
    let D := T.inner.leg₀ T.W
    let E := T.inner.leg₁ T.W
    let F := T.inner.leg₂ T.W
    let a := (D.home 11).card
    let b := (E.home 11).card
    let c := (F.home 11).card
    Layer26 11 D E F ∧ (spare 11 D E F).card = 0 ∧ used 11 D E F = 0 ∧
    (good26 a b c ∨ good26 b c a ∨ good26 c a b) ∧
    internal26 F D E 11 = prize26 a ∧ internal26 D E F 11 = prize26 b ∧
    internal26 E F D 11 = prize26 c := by
  obtain ⟨P,low,big⟩ := T.budget26 n
  exact ⟨P,P.shape26 (by omega) (by omega)⟩

end
end H30
