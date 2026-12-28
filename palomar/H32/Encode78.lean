module
public import H32.Transfer78
@[expose] public section

/-! Band scripts at gates 14 to 16. Adapted from Sharp.SortStable and
Sharp.SortEncode, with a distinguished inactive shift at 16. -/
namespace H30
noncomputable section
open Finset H30.Finite
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s}
variable {r g t u k : Nat} {x y z v w : α}

open Transfer78

def Finite.Hit.three78 (h : Hit) : Bool := decide (14 ≤ h.g ∧ h.g ≤ 16)
def three78 (hs : List Hit) : Nat := hs.countP Hit.three78
def middle78 (hs : List Hit) : Nat := hs.countP (fun h => h.g == 15)

theorem middle78_append (l r : List Hit) : middle78 (l++r) = middle78 l + middle78 r :=
  List.countP_append

def indep78 (h j : Hit) := key j < key h → h.i+1 < j.i ∨ j.i+1 < h.i

/-- Within a half-period path, the active hits of a face are a list of
physical gate, local gate pairs with repetitions and their order retained. -/
def faceScript78 (side : Bool) (hs : List Hit) :=
  ((hs.filter Hit.three78).filter fun h => h.second == side).map fun h => (h.g,h.i)

/-- Count the internal low steps on one active face. -/
def faceLow78 (side : Bool) (hs : List Hit) :=
  hs.countP fun h => h.second == side && h.g == 13

@[simp] theorem faceScript_append78 (side : Bool) (as bs : List Hit) :
    faceScript78 side (as ++ bs) = faceScript78 side as ++ faceScript78 side bs := by
  simp only [faceScript78,List.filter_append,List.map_append]

@[simp] theorem faceLow_append78 (side : Bool) (as bs : List Hit) :
    faceLow78 side (as ++ bs) = faceLow78 side as + faceLow78 side bs :=
  List.countP_append

@[simp] theorem three_append78 (as bs : List Hit) :
    three78 (as ++ bs) = three78 as + three78 bs := List.countP_append

theorem hit_three_eq78 {h : Hit} : h.three78 = true ↔ wide 13 h.g := by
  simp only [Hit.three78,decide_eq_true_eq,wide,Nat.reduceAdd]

namespace Leg
variable (D : Leg s)
variable {emit : Nat → α → Hit} {side : Bool}

theorem copy_script78
    (ok : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U →
        ((emit t y).three78 = true ∧ (emit t y).second = side ↔ wide 13 (D.rank t y)) ∧
        (wide 13 (D.rank t y) → (emit t y).g = D.rank t y ∧ (emit t y).i = D.prior U t y))
    (n : Nat) : faceScript78 side (D.copyAt U emit n) = D.trail U 13 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases picked : ∃ x y, D.step n x y ∧ x ∈ U ∧ y ∈ U
    · obtain ⟨x,y,e,hx,hy⟩ := picked
      rw [D.copy_step emit e hx hy,faceScript_append78,ih,D.trail_step _ e hx hy]
      obtain ⟨h,g⟩ := ok e hx hy
      by_cases b : wide 13 (D.rank n y)
      · obtain ⟨yes,s⟩ := h.mpr b
        rw [ite_eq_left b]
        simp only [faceScript78,List.filter_cons,List.filter_nil,yes,s,beq_self_eq_true,
          ite_true,List.map_cons,List.map_nil,(g b).1,(g b).2]
      · rw [ite_eq_right b]
        by_cases a : (emit n y).three78 = true
        · have ne : (emit n y).second ≠ side := fun u => b (h.mp ⟨a,u⟩)
          simp [faceScript78,a,ne]
        · simp [faceScript78,a]
    · rw [D.copy_idle _ picked,D.trail_idle _ picked,ih]

theorem copy_no_script78
    (absent : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U →
      (emit t y).three78 = true → (emit t y).second ≠ side)
    (n : Nat) : faceScript78 side (D.copyAt U emit n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases picked : ∃ x y, D.step n x y ∧ x ∈ U ∧ y ∈ U
    · obtain ⟨x,y,e,hx,hy⟩ := picked
      rw [D.copy_step emit e hx hy,faceScript_append78,ih]
      by_cases a : (emit n y).three78 = true
      · simp [faceScript78,a,absent e hx hy a]
      · simp [faceScript78,a]
    · rw [D.copy_idle _ picked,ih]

end Leg

def sortSafe78 (h j : Hit) : Prop :=
  indep78 h j ∧ (h.three78 = true → j.three78 = true → key h ≤ key j)

theorem sortSafe78.of_order {h j : Hit} (ok : key h ≤ key j) : sortSafe78 h j :=
  ⟨fun q => (not_lt.mpr ok q).elim,fun _ _ => ok⟩

namespace Leg
variable (D : Leg s) {side : Bool}

def stamped78 (U : Finset α) (side : Bool) (t : Nat) (y : α) : Hit :=
  ⟨side,D.depth 13 U t y + D.prior U t y,D.prior U t y⟩

theorem stamp_key78 : key (D.stamped78 U side t y) =
    if side then 33-D.depth 13 U t y else D.depth 13 U t y := by
  simp only [key,stamped78,Nat.add_sub_cancel]

theorem stamp_flip78 (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    D.rev.stamped78 U side (D.len-1-t) x = D.stamped78 U side t y := by
  unfold stamped78
  rw [D.flip_depth e hx hy,(D.rev_offset e hx hy).2]

theorem stamp_agree78 (sub : U ⊆ s) (disj : Disjoint (D.home 13) U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (lo : 13 ≤ g) (hi : g ≤ 16) :
    (D.stamped78 U side t y).g = g ↔ D.rank t y = g :=
  (D.depth_agree sub disj e hx hy lo hi).symm

theorem stamp_band78 (sub : U ⊆ s) (disj : Disjoint (D.home 13) U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    (D.stamped78 U side t y).three78 = true ↔ wide 13 (D.rank t y) := by
  rw [hit_three_eq78]
  constructor
  · intro h
    have a := (D.stamp_agree78 (side:=side) sub disj e hx hy
      (by have := h.1;omega) h.2).mp rfl
    rwa [a]
  · intro h
    have a := (D.stamp_agree78 (side:=side) sub disj e hx hy
      (by have := h.1;omega) h.2).mpr rfl
    rwa [a]

theorem depth_order78 (sub : U ⊆ s) (disj : Disjoint (D.home 13) U) (o : Outward D U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (f : D.step u v w) (hv : v ∈ U) (hw : w ∈ U) (tu : t < u)
    (a : (D.stamped78 U side t y).three78 = true) (b : (D.stamped78 U side u w).three78 = true) :
    D.depth 13 U t y ≤ D.depth 13 U u w := by
  have := D.depth_band sub disj e hx hy ((D.stamp_band78 sub disj e hx hy).mp a)
  have := D.depth_band sub disj f hv hw ((D.stamp_band78 sub disj f hv hw).mp b)
  have := o.monotone (13+2) tu.le f.1.le
  omega

theorem stamp_left78 (sub : U ⊆ s) (disj : Disjoint (D.home 13) U) (o : Outward D U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (f : D.step u v w) (hv : v ∈ U) (hw : w ∈ U) (tu : t < u) :
    sortSafe78 (D.stamped78 U false t y) (D.stamped78 U false u w) := by
  simp only [sortSafe78,indep78,D.stamp_key78,Bool.false_eq_true,ite_false]
  exact ⟨fun inv => .inr (D.depth_gap o e hx f hw tu inv),
    D.depth_order78 sub disj o e hx hy f hv hw tu⟩

theorem stamp_right78 (sub : U ⊆ s) (disj : Disjoint (D.home 13) U) (o : Outward D.rev U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (f : D.step u v w) (hv : v ∈ U) (hw : w ∈ U) (tu : t < u) :
    sortSafe78 (D.stamped78 U true t y) (D.stamped78 U true u w) := by
  have ut := f.1
  rw [← D.stamp_flip78 e hx hy,← D.stamp_flip78 f hv hw]
  simp only [sortSafe78,indep78,stamp_key78,ite_true]
  have lt : D.len-1-u < D.len-1-t := by omega
  refine ⟨fun inv => .inl (D.rev.depth_gap (r:=13) o (D.back_step f) hw (D.back_step e) hx lt ?_),?_⟩
  · omega
  · intro a b
    have := D.rev.depth_order78 sub disj o (D.back_step f) hw hv (D.back_step e) hy hx lt b a
    omega

structure Stamped78 (U : Finset α) (side : Bool) (hs : List Hit) : Prop where
  center : middle78 hs = D.inside U 15
  area : three78 hs = D.area U 13
  low : faceLow78 side hs = D.inside U 13
  other : ∀ d, d ≠ side → faceLow78 d hs = 0
  script : faceScript78 side hs = D.trail U 13 D.len
  blank : ∀ d, d ≠ side → faceScript78 d hs = []
  every : ∀ h ∈ hs, D.produced U (D.stamped78 U side) h

theorem tag_ok78 (sub : U ⊆ s) (disj : Disjoint (D.home 13) U)
    {lab : α → Nat} {hs : List Hit}
    (log : D.Written U lab (D.stamped78 U side) sortSafe78 D.len hs)
    (eq : hs = D.copyAt U (D.stamped78 U side) D.len) :
    D.Stamped78 U side hs := by
  subst hs
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ m => log.origin m⟩
  · apply D.copy_count _ _ _ (fun g => g = 15)
    intro t x y e hx hy
    rw [beq_iff_eq]
    exact D.stamp_agree78 sub disj e hx hy (by decide) (by decide)
  · exact D.copy_count _ _ _ (wide 13) fun e hx hy => D.stamp_band78 sub disj e hx hy
  · apply D.copy_count _ _ _ (fun g => g = 13)
    intro t x y e hx hy
    rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq,and_iff_right (show
      (D.stamped78 U side t y).second = side from rfl)]
    exact D.stamp_agree78 sub disj e hx hy le_rfl (by decide)
  · intro d ne
    apply D.copy_zero
    intro t x y _ _ _
    simp [stamped78,Ne.symm ne]
  · apply D.copy_script78
    intro t x y e hx hy
    rw [D.stamp_band78 sub disj e hx hy,and_iff_left (show
      (D.stamped78 U side t y).second = side from rfl)]
    exact ⟨Iff.rfl,fun h => ⟨(D.stamp_agree78 sub disj e hx hy (by have := h.1;omega)
      h.2).mpr rfl,rfl⟩⟩
  · intro d ne
    exact D.copy_no_script78 (fun _ _ _ _ => Ne.symm ne) _

def silent78 (U : Finset α) (t : Nat) (y : α) : Hit :=
  ⟨false,16 + D.prior U t y,D.prior U t y⟩

theorem silent_key78 : key (D.silent78 U t y) = 16 := by simp [silent78,key]

theorem silent_high78 (e : D.step t x y) (hx : x ∈ U) :
    16 < (D.silent78 U t y).g := by
  have := D.prior_lt hx e.2.1
  simp only [silent78]
  omega

theorem silent_zero78 (U : Finset α) : middle78 (D.copyAt U (D.silent78 U) D.len) = 0 := by
  apply D.copy_zero
  intro t x y e hx _
  have h := D.silent_high78 e hx
  simp [show (D.silent78 U t y).g ≠ 15 by omega]

theorem silent_three78 (U : Finset α) : three78 (D.copyAt U (D.silent78 U) D.len) = 0 := by
  apply D.copy_zero
  intro t x y e hx _
  have := D.silent_high78 e hx
  simp only [Hit.three78,decide_eq_false_iff_not]
  omega

theorem silent_low78 (U : Finset α) (side : Bool) :
    faceLow78 side (D.copyAt U (D.silent78 U) D.len) = 0 := by
  apply D.copy_zero
  intro t x y e hx _
  have h := D.silent_high78 e hx
  simp [show (D.silent78 U t y).g ≠ 13 by omega]

theorem silent_script78 (U : Finset α) (side : Bool) :
    faceScript78 side (D.copyAt U (D.silent78 U) D.len) = [] := by
  apply D.copy_no_script78
  intro t x y e hx _ h
  have := D.silent_high78 e hx
  have := (hit_three_eq78.mp h).2
  omega

end Leg
end
end H30
