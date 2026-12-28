module
public import H32.Enumerate78
public import H32.Profile78
public import Sharp.BudgetCost
@[expose] public section

/-! Projected local obligations. The numerical bounds will concern these
finite paths only. No legality of an input table is assumed here. -/
namespace H30.Budget78
open H30.Finite Finset

def occupied (s : Bool) (hs : List Hit) : Finset Nat :=
  ((hs.filter fun h => h.second == s && h.g == 15).map Hit.i).toFinset

def weight (hs : List Hit) :=
  2*middle78 hs - ((occupied false hs).card + (occupied true hs).card)

def capped (a : Nat) (side : Bool) (x : List Nat) (hs : List Hit) :=
  ∀ h ∈ hs, h.second = side → ∀ j n, x[j]? = some n → h.g-h.i ≤ a+j → h.i < n

def fees (k a b : Nat) (x : List Nat) :=
  Budget.charge x (16-a) + Budget.charge (Budget.bar k x) (16-b)

structure Group (k a b m e f : Nat) (x : List Nat) (hs : List Hit) : Prop where
  projection : Projection k a b none 0 hs
  left : faceLow78 false hs = e
  right : faceLow78 true hs = f
  size : x.length = m
  sorted : x.Pairwise (· ≤ ·)
  bound : ∀ j ∈ x, j ≤ k
  first : capped a false x hs
  second : capped b true (Budget.bar k x) hs

def Limit (k a b m e f n : Nat) : Prop :=
  ∀ x hs, Group k a b m e f x hs → weight hs + fees k a b x ≤ n

end H30.Budget78

namespace H30
open Finset H30.Finite
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}
variable {U Z : Finset α} {hs : List Hit}

namespace Leg

theorem projected_cap78 (D : Leg s) {a : Nat} {side : Bool} (zs : Z ⊆ s)
    (src : ∀ h ∈ hs, h.second = side → ∀ z ∈ Z,
       h.g-h.i ≤ a + D.prior Z 0 z → h.i < D.prior U 0 z) :
    Budget78.capped a side (D.vector U Z) hs := by
  intro h m r j n eq bound
  have lo := (List.getElem?_eq_some_iff.mp eq).choose
  rw [D.vector_length] at lo
  obtain ⟨z,hz,rfl⟩ := D.vector_index zs lo
  rw [D.vector_get U hz zs] at eq
  rw [← Option.some.inj eq]
  exact src h m r z hz bound

theorem occupied_subset78 (D : Leg s) {side : Bool} (sub : U ⊆ s)
    (src : ∀ h ∈ hs, h.second = side → wide 13 h.g → D.cell U h.g h.i) :
    Budget78.occupied side hs ⊆ D.seen78 U D.len := by
  intro i hi
  simp only [Budget78.occupied,List.mem_toFinset,List.mem_map,List.mem_filter,
    Bool.and_eq_true,beq_iff_eq] at hi
  obtain ⟨h,⟨m,d,g⟩,rfl⟩ := hi
  rw [D.seen78_final sub]
  have c := src h m d (by rw [g]; unfold wide; omega)
  rwa [g] at c

end Leg

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem group78 (path : SharpProfile78 A B C hs) :
    let x := A.vector (B.home 13) (spare 13 A B C)
    Budget78.Group (B.home 13).card (A.home 13).card (C.home 13).card
      (spare 13 A B C).card (A.inside (B.home 13) 13) (C.inside (B.home 13) 13) x hs ∧
    costs78 A B C = Budget78.fees (B.home 13).card (A.home 13).card (C.home 13).card x ∧
    score78 A B C ≤ Budget78.weight hs := by
  have sub : spare 13 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have dis : Disjoint (B.home 13) (spare 13 A B C) :=
    disjoint_left.mpr fun _ m z => (mem_spare.mp z).2.2.1 m
  have rev := P.ca.vector_bar (B.home_sub 13) sub dis
  dsimp only
  refine ⟨⟨path.path,path.low_left,path.low_right,A.vector_length _ _,
    A.vector_mono _ sub,A.vector_bound sub,A.projected_cap78 sub path.cap_left,?_⟩,?_,?_⟩
  · rw [← rev]
    exact C.rev.projected_cap78 sub path.cap_right
  · unfold costs78 Budget78.fees
    rw [A.charge_vector _ sub,C.rev.charge_vector _ sub,rev]
  · have l := card_le_card (A.occupied_subset78 (B.home_sub 13) path.first)
    have r := card_le_card (C.occupied_subset78 (B.home_sub 13) path.second)
    unfold score78 Budget78.weight
    rw [path.center]
    omega

theorem limit78 {n : Nat}
    (h : Budget78.Limit (B.home 13).card (A.home 13).card (C.home 13).card
      (spare 13 A B C).card (A.inside (B.home 13) 13) (C.inside (B.home 13) 13) n) :
    win78 A B C ≤ n := by
  obtain ⟨hs,q⟩ := P.sorted_profile78
  obtain ⟨g,eq,le⟩ := P.group78 q
  have := h _ _ g
  unfold win78
  rw [eq]
  omega

end Frame78
end
end H30
