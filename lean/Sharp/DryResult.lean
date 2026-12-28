module

public import Sharp.DryMasks
public import Sharp.DryScene
public import Sharp.Cases

@[expose] public section

/-! The cyclic elimination after the scalar caps and the three mask
catalogues. The only finite premises here are stated explicitly in
H30.Dry.Caps. No classification of equality at 70 is used. -/
namespace H30.Dry
open H30.Finite

/-- Isolate the small-group hypotheses so that alternative large-group
bounds can share the same final joins. -/
structure Core : Prop where
  w5_12_10 : WCap 5 12 10 9
  w6_12_9 : WCap 6 12 9 13
  w6_11_10 : WCap 6 11 10 14
  w7_12_8 : WCap 7 12 8 17
  w7_11_9 : WCap 7 11 9 18
  w7_10_10 : WCap 7 10 10 19
  w8_12_7 : WCap 8 12 7 22
  w8_11_8 : WCap 8 11 8 22
  w8_10_9 : WCap 8 10 9 24
  w9_12_6 : WCap 9 12 6 27
  w9_11_7 : WCap 9 11 7 27
  w9_10_8 : WCap 9 10 8 29
  w9_9_9 : WCap 9 9 9 30
  w10_12_5 : WCap 10 12 5 33
  w10_11_6 : WCap 10 11 6 33
  w10_10_7 : WCap 10 10 7 33
  w10_9_8 : WCap 10 9 8 35
  m9_8_10 : MaskCap 9 8 10 29 p9_8_10
  m10_9_8 : MaskCap 10 9 8 35 p10_9_8
  top : MaskCap 9 9 9 30 topTags
  next : MaskCap 9 9 9 29 nextTags
  banned : BannedCap

theorem Caps.core (D : Caps) : Core := ⟨
  D.w5_12_10,
  D.w6_12_9,
  D.w6_11_10,
  D.w7_12_8,
  D.w7_11_9,
  D.w7_10_10,
  D.w8_12_7,
  D.w8_11_8,
  D.w8_10_9,
  D.w9_12_6,
  D.w9_11_7,
  D.w9_10_8,
  D.w9_9_9,
  D.w10_12_5,
  D.w10_11_6,
  D.w10_10_7,
  D.w10_9_8,
  D.m9_8_10,D.m10_9_8,D.top,D.next,D.banned⟩

namespace Core
variable (D : Core) {xs ys zs : List Hit}
include D

theorem middle_case (C : Cycle 8 9 10 xs ys zs)
    (high : 88 ≤ weight xs + weight ys + weight zs) : False := by
  have := D.w8_10_9 C.left
  have := WCap.flip D.w9_10_8 C.middle
  have := D.w10_9_8 C.right
  exact no_rectangle (D.m9_8_10 C.middle (by omega)) (D.m10_9_8 C.right (by omega)) C.first

theorem high_list (p : Projection 9 9 9 none 0 xs) (h : 29 ≤ weight xs) :
    mask xs ∈ highs := by
  have := D.w9_9_9 p
  apply List.mem_append.mpr
  by_cases e : weight xs = 30
  · exact .inl (D.top p e)
  · exact .inr (D.next p (by omega))

theorem high_triple (p : Projection 9 9 9 none 0 xs) (q : Projection 9 9 9 none 0 ys)
    (r : Projection 9 9 9 none 0 zs) (a : Avoid 9 xs ys) (b : Avoid 9 ys zs) (c : Avoid 9 zs xs)
    (x : weight xs = 30) (y : 29 ≤ weight ys) (z : 29 ≤ weight zs) : False :=
  no_triangle (D.top p x) (D.high_list q y) (D.high_list r z) a b c

theorem low_triple (p : Projection 9 9 9 none 0 xs) (q : Projection 9 9 9 none 0 ys)
    (r : Projection 9 9 9 none 0 zs) (a : Avoid 9 xs ys) (b : Avoid 9 ys zs) (c : Avoid 9 zs xs)
    (x : weight xs = 30) (y : weight ys = 30) (z : 28 ≤ weight zs) : False := by
  have := D.banned r (forced (D.top p x) (D.top q y) a b c)
  omega

theorem balanced_case (C : Cycle 9 9 9 xs ys zs)
    (high : 88 ≤ weight xs + weight ys + weight zs) : False := by
  obtain ⟨x,y,z,_,a,b,c⟩ := C
  have := D.w9_9_9 x
  have := D.w9_9_9 y
  have := D.w9_9_9 z
  by_cases l : weight xs < 29
  · exact D.low_triple y z x a b c (by omega) (by omega) (by omega)
  by_cases m : weight ys < 29
  · exact D.low_triple z x y b c a (by omega) (by omega) (by omega)
  by_cases r : weight zs < 29
  · exact D.low_triple x y z c a b (by omega) (by omega) (by omega)
  by_cases t : weight xs = 30
  · exact D.high_triple x y z c a b t (by omega) (by omega)
  by_cases u : weight ys = 30
  · exact D.high_triple y z x a b c u (by omega) (by omega)
  exact D.high_triple z x y b c a (by omega) (by omega) (by omega)

end Core

theorem Caps.exclusion (D : Caps) {a b c : Nat} {xs ys zs : List Hit}
    (cand : (a,b,c) ∈ Budget.noFree) (C : Cycle a b c xs ys zs)
    (H : 88 ≤ weight xs + weight ys + weight zs) : False := by
  have S := D.core
  simp only [Budget.noFree,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at cand
  rcases cand with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have := S.w5_12_10 C.left
    have := WCap.flip S.w10_12_5 C.middle
    have := D.w12_10_5 C.right
    omega
  · have := S.w6_12_9 C.left
    have := WCap.flip S.w9_12_6 C.middle
    have := D.w12_9_6 C.right
    omega
  · have := S.w6_11_10 C.left
    have := WCap.flip S.w10_11_6 C.middle
    have := D.w11_10_6 C.right
    omega
  · have := S.w7_12_8 C.left
    have := WCap.flip S.w8_12_7 C.middle
    have := D.w12_8_7 C.right
    omega
  · have := S.w7_11_9 C.left
    have := WCap.flip S.w9_11_7 C.middle
    have := D.w11_9_7 C.right
    omega
  · have := S.w7_10_10 C.left
    have := WCap.flip S.w10_10_7 C.middle
    have := S.w10_10_7 C.right
    omega
  · have := S.w8_11_8 C.left
    have := WCap.flip S.w8_11_8 C.middle
    have := D.w11_8_8 C.right
    omega
  · exact S.middle_case C H
  · exact S.balanced_case C H

end H30.Dry

namespace H30
noncomputable section
open Finset H30.Finite
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s}
variable {r g t u k : Nat} {x y z v w : α}

theorem Scene.no_free_empty (P : Scene 12 A B C)
    (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card)
    (zero : (spare 12 A B C).card = 0) (D : Dry.Caps) : False := by
  obtain ⟨_,L⟩ := P.rot.rot.sorted_profile
  obtain ⟨_,M⟩ := P.sorted_profile
  obtain ⟨_,N⟩ := P.rot.sorted_profile
  exact D.exclusion (P.no_free_cases ha hb zero) (P.dry_cycle zero L M N) (P.dry_high zero L M N)

end
end H30
