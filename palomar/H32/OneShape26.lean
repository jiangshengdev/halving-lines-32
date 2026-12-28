module
public import H32.QuadRows26
public import H32.Shape26
@[expose] public section

/-! Classification allowing one extra shallow event. Retain the low
count on each group, but do not need to tell its two sides apart. -/
namespace H30
open Lengths

def room26 (a m e : Nat) := max (15-a-m) (4+e)

def amount26 (k a b m e : Nat) :=
  pairs k + k*m - pairs (k-room26 a m e) - pairs (k-room26 b m e)

def exceptional26 (k a b : Nat) : Prop := k=8 ∧ (a=7 ∧ b=11 ∨ a=11 ∧ b=7)
instance (k a b : Nat) : Decidable (exceptional26 k a b) := by unfold exceptional26; infer_instance

def offer26 (k a b m e : Nat) :=
  let n := amount26 k a b m e
  if m=0 ∧ exceptional26 k a b then min 24 n else n

def shapeMore26 (a b c : Nat) : Prop :=
  good26 a b c ∨ (a=8 ∧ b=8 ∧ c=10)
instance (a b c : Nat) : Decidable (shapeMore26 a b c) := by unfold shapeMore26;infer_instance

def assignments26 : List (Nat × Nat × Nat × Nat) :=
  [(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]

theorem account26 {m e f g : Nat} (small : m+e+f+g≤1) :
    (m,e,f,g) ∈ assignments26 := by
  simp only [assignments26,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem totals26 :
    ((List.range 12).all fun a => (List.range 12).all fun b =>
      (List.range 12).all fun c => assignments26.all fun (m,e,f,g) => decide (
       a+b+c+m=26 →
       147 ≤ (58-16*m) + offer26 a c b m e + offer26 b a c m f + offer26 c b a m g →
       m=0 ∧ (shapeMore26 a b c ∨ shapeMore26 b c a ∨ shapeMore26 c a b))) = true := by
  decide +kernel

noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

def Rare26 (α : Type) : Prop :=
  ∀ {s : Finset α} {A B C : Leg s}, Layer26 11 A B C →
    (B.home 11).card=8 → (A.home 11).card=7 → (C.home 11).card=11 →
    innerLow 11 A B C ≤ 1 → internal26 A B C 11 ≤ 24

theorem zero_cost26 (zero : (spare 11 A B C).card=0) : cost26 A B C 11 = 0 := by
  simp [cost26,Leg.charge,card_eq_zero.mp zero]

namespace Layer26
variable (P : Layer26 11 A B C)
include P

theorem amount_bound26 (light : (spare 11 A B C).card + innerLow 11 A B C ≤ 1) :
    internal26 A B C 11 + cost26 A B C 11 ≤
    amount26 (B.home 11).card (A.home 11).card (C.home 11).card
      (spare 11 A B C).card (innerLow 11 A B C) := by
  unfold amount26 room26
  unfold innerLow at light ⊢
  have := P.population
  have h := P.raw_row26 (S:=max (15-(A.home 11).card-(spare 11 A B C).card)
    (4+(A.inside (B.home 11) 11+C.inside (B.home 11) 11)))
    (T:=max (15-(C.home 11).card-(spare 11 A B C).card)
    (4+(A.inside (B.home 11) 11+C.inside (B.home 11) 11)))
    (by omega) (le_max_left _ _) (le_max_left _ _) (by omega) (by omega) (by omega)
  omega

theorem offer_bound26 (rare : Rare26 α) (light : (spare 11 A B C).card + innerLow 11 A B C ≤ 1) :
    internal26 A B C 11 + cost26 A B C 11 ≤
    offer26 (B.home 11).card (A.home 11).card (C.home 11).card
      (spare 11 A B C).card (innerLow 11 A B C) := by
  have h := P.amount_bound26 light
  unfold offer26
  dsimp only
  split
  · rename_i cond
    obtain ⟨z,k,p⟩ := cond
    refine le_min ?_ h
    rw [zero_cost26 z,Nat.add_zero]
    rcases p with ⟨a,b⟩|⟨a,b⟩
    · exact rare P k a b (by omega)
    · have l : innerLow 11 C.rev B.rev A.rev ≤ 1 := by
        simp only [innerLow,Leg.rev_home,Leg.inside_rev] at light ⊢
        omega
      have v := rare P.rot.rot.dual k b a l
      simp only [internal26,Leg.rev_home,Leg.quadArea_rev] at v
      unfold internal26
      omega
  · exact h

theorem mixed26 (few : (spare 11 A B C).card ≤ 1) :
    fourVol A B C 11 ≤
      (58-16*(spare 11 A B C).card) +
      (internal26 C A B 11 + cost26 C A B 11) +
      (internal26 A B C 11 + cost26 A B C 11) +
      (internal26 B C A 11 + cost26 B C A 11) := by
  rcases few.eq_or_lt with one|zero
  · have := P.mixed_one26 one
    omega
  · have := P.gross26 (by omega)
    omega

theorem one_shape26 (rare : Rare26 α) (low : total3 A B C 11 ≤ 8) (big : 147 ≤ fourVol A B C 11) :
    let a := (A.home 11).card
    let b := (B.home 11).card
    let c := (C.home 11).card
    (spare 11 A B C).card = 0 ∧
    (shapeMore26 a b c ∨ shapeMore26 b c a ∨ shapeMore26 c a b) := by
  have f := P.budget
  unfold used at f
  have x := P.rot.rot.offer_bound26 rare (by rw [spare_rot,spare_rot];omega)
  have y := P.offer_bound26 rare (by omega)
  have z := P.rot.offer_bound26 rare (by rw [spare_rot];omega)
  rw [spare_rot,spare_rot] at x
  rw [spare_rot] at z
  have high := P.mixed26 (by omega)
  have lim (X : Leg s) (cap : (X.home 11).card ≤ 11) :
      (X.home 11).card ∈ List.range 12 := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp totals26
    _ (lim A P.cap)) _ (lim B P.rot.cap)) _ (lim C P.rot.rot.cap)
  have mem : ((spare 11 A B C).card,innerLow 11 C A B,innerLow 11 A B C,innerLow 11 B C A)
      ∈ assignments26 := account26 (by omega)
  have fine := of_decide_eq_true (List.all_eq_true.mp ok _ mem)
  dsimp only at fine
  exact fine P.population (by omega)

end Layer26
end
end H30
