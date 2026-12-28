module

public import Sharp.AlignModel
public import Sharp.TightMixed

@[expose] public section

/-! A physical image of the reservoir automaton. Positions are zero based,
so the visible slots have ranks 12 through 15. The color of a label, the
color at a given rank, and the prefix counts are kept separate. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

open Align
variable {U V Z : Finset α}


namespace Align

def shade (U V : Finset α) (x : α) : Hue :=
  if x ∈ U then .u else if x ∈ V then .v else .z

@[simp] theorem shade_u : shade U V x = .u ↔ x ∈ U := by by_cases m : x ∈ V <;> simp [shade,m]

theorem shade_v (disj : Disjoint U V) : shade U V x = .v ↔ x ∈ V := by
  by_cases m : x ∈ U
  · simp [shade,m,disjoint_left.mp disj m]
  · simp [shade,m]

theorem mark_hit {c d : Hue} {p : Prop} (h : c=d ↔ p) : mark c d = hit p := by
  by_cases b : c=d
  · rw [mark,ite_eq_left b,hit_yes (h.mp b)]
  · rw [mark,ite_eq_right b,hit_no (mt h.mpr b)]

theorem Frame.equal {p q : Frame} (a : p.p=q.p) (b : p.w=q.w) (c : p.x=q.x)
    (d : p.y=q.y) (e : p.z=q.z) (f : p.after14=q.after14) : p=q := by
  cases p; cases q
  simp only [Frame.mk.injEq]
  exact ⟨a,b,c,d,e,f⟩
end Align

namespace Leg
variable (D : Leg s)

def sight (U V : Finset α) (t k : Nat) : Hue :=
  if D.holds U k t then .u else if D.holds V k t then .v else .z

def colors (U V Z : Finset α) (k t : Nat) : Count :=
  ⟨D.front U k t,D.front Z k t,D.front V k t⟩

def view (U V Z : Finset α) (t : Nat) : Frame :=
  ⟨D.colors U V Z 12 t, D.sight U V t 12, D.sight U V t 13,
    D.sight U V t 14, D.sight U V t 15, decide (D.locked t)⟩

theorem sight_at (us : U ⊆ s) (vs : V ⊆ s) (hz : z ∈ s) (p : D.rank t z = k) :
    D.sight U V t k = shade U V z := by
  simp only [sight,shade,D.at_slot us hz p,D.at_slot vs hz p]

theorem sight_same (U V : Finset α) (ht : t < D.len)
    (off : ∀ x y, D.step t x y → D.rank t y ≠ k ∧ D.rank t y ≠ k+1) :
    D.sight U V (t+1) k = D.sight U V t k := by
  simp only [sight,D.slot_same ht off]

theorem sight_away (U V : Finset α) (e : D.step t x y)
    (off : D.rank t y ≠ k) (far : D.rank t y ≠ k+1) :
    D.sight U V (t+1) k = D.sight U V t k := by
  simp only [sight,D.near_slot e off far]

theorem front_mark (sub : U ⊆ s) (hz : z ∈ s) (p : D.rank t z = k) :
    D.front U (k+1) t = D.front U k t + hit (z ∈ U) := by
  by_cases m : z ∈ U
  · rw [hit_yes m,D.inc_front sub m k p]
  · rw [hit_no m,D.same_front sub hz m k p,Nat.add_zero]

theorem front_transfer (U : Finset α) (e : D.step t x y) (p : D.rank t y = k) :
    D.front U k (t+1) = D.front U k t + hit (y ∈ U) - hit (x ∈ U) := by
  have h := D.front_step e U k
  simp only [p,and_true] at h
  omega

theorem front_away (U : Finset α) (e : D.step t x y) (p : D.rank t y ≠ k) :
    D.front U k (t+1) = D.front U k t := by
  have h := D.front_step e U k
  simp only [p,and_false,hit_no not_false,Nat.add_zero] at h
  exact h.symm

theorem colors_away (U V Z : Finset α) (e : D.step t x y) (p : D.rank t y ≠ k) :
    D.colors U V Z k (t+1) = D.colors U V Z k t := by
  simp only [colors,D.front_away _ e p]

end Leg

abbrev screen (A B C : Leg s) (t : Nat) :=
  A.view (B.home 12) (C.home 12) (spare 12 A B C) t

abbrev palette (A B C : Leg s) : Count :=
  ⟨(B.home 12).card, (spare 12 A B C).card, (C.home 12).card⟩

namespace Scene
variable (P : Scene 12 A B C)
include P

omit P in
theorem shade_z (hz : z ∈ s) (no : z ∉ A.home 12) :
    shade (B.home 12) (C.home 12) z = .z ↔ z ∈ spare 12 A B C := by
  by_cases m : z ∈ B.home 12 <;> simp [shade,m,mem_spare,hz,no]

theorem shade_order (e : A.step t x y) :
    (shade (B.home 12) (C.home 12) x).value ≤ (shade (B.home 12) (C.home 12) y).value := by
  by_cases m : y ∈ B.home 12
  · simp [shade,m,P.right e m]
  by_cases n : x ∈ B.home 12
  · simp [shade,n,Hue.value]
  by_cases h : x ∈ C.home 12
  · simp [shade,m,n,h,P.from_left e h]
  by_cases q : y ∈ C.home 12 <;> simp [shade,m,n,h,q,Hue.value]

theorem colors_add (ht : t ≤ A.len) (lo : 12 ≤ k) (hi : k < 16) :
    A.colors (B.home 12) (C.home 12) (spare 12 A B C) (k+1) t =
      (A.colors (B.home 12) (C.home 12) (spare 12 A B C) k t).add
        (A.sight (B.home 12) (C.home 12) t k) := by
  have len := P.size
  obtain ⟨z,hz,rk⟩ := A.w.has_rank (A.stamp t) (i:=k) (by omega)
  change A.rank t z = k at rk
  have out : z ∉ A.home 12 := fun m => (Nat.not_lt_of_ge lo) (rk ▸ A.stays m ht)
  have sub : spare 12 A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  rw [A.sight_at (B.home_sub _) (C.home_sub _) hz rk]
  simp only [Leg.colors,Count.add,A.front_mark (B.home_sub _) hz rk,
    A.front_mark (C.home_sub _) hz rk,A.front_mark sub hz rk,
    mark_hit shade_u,mark_hit (shade_v P.rot.disj),mark_hit (shade_z hz out)]

theorem cut_eq (ht : t ≤ A.len) (lo : 12 ≤ k) (hi : k ≤ 16) :
    (screen A B C t).cut k = A.colors (B.home 12) (C.home 12) (spare 12 A B C) k t := by
  have a := P.colors_add ht (k:=12) (by omega) (by omega)
  have b := P.colors_add ht (k:=13) (by omega) (by omega)
  have c := P.colors_add ht (k:=14) (by omega) (by omega)
  have d := P.colors_add ht (k:=15) (by omega) (by omega)
  simp only [Nat.reduceAdd] at a b c d
  have cases : k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp only [d,c,b,a,Frame.cut,screen,Leg.view]

end Scene
end
end H30
