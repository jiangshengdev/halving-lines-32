module

public import Sharp.DrySeparation
public import Sharp.DryResult

@[expose] public section

/-! Smaller alternative to the unconditional 11- and 12-label certificates.
The only surviving allocations after the small weight caps are explicit. -/
namespace H30.Dry
open H30.Finite Budget

def hard : List Active := [
  ⟨0,7,8,12,0,1,1,0,0,0,18,22,50⟩,
  ⟨0,7,9,11,0,0,0,0,0,2,18,26,44⟩,
  ⟨0,7,9,11,0,0,0,0,2,0,18,26,44⟩,
  ⟨0,8,8,11,0,0,0,0,0,2,22,22,46⟩,
  ⟨0,8,8,11,0,0,0,0,2,0,22,22,46⟩]

def trial (q : Active) (u v : Nat) := min u q.ga + min v q.gb + q.gc < 88

instance (q : Active) (u v : Nat) : Decidable (trial q u v) := by
  unfold trial
  infer_instance

def tests (q : Active) : Bool :=
  let dims := (q.a,q.b,q.c)
  decide (q ∈ hard) ||
    decide ((dims = (5,10,12) → trial q 9 33) ∧
      (dims = (6,9,12) → trial q 13 27) ∧ (dims = (6,10,11) → trial q 14 33) ∧
      (dims = (7,8,12) → trial q 17 22) ∧ (dims = (7,9,11) → trial q 18 27) ∧
      (dims = (8,8,11) → trial q 22 22))

set_option maxHeartbeats 0 in
theorem validated : examWith tests 0 = true := by decide +kernel

theorem cannot {q : Active} {u v : Nat} {xs ys zs : List Hit}
    (lx : weight xs ≤ q.ga) (ly : weight ys ≤ q.gb) (lz : weight zs ≤ q.gc)
    (h : 88 ≤ weight xs + weight ys + weight zs) (x : weight xs ≤ u) (y : weight ys ≤ v)
    (t : trial q u v) : False := by
  unfold trial at t
  omega

theorem Core.restrict (D : Core) {q : Active} {xs ys zs : List Hit}
    (cand : (q.a,q.b,q.c) ∈ noFree)
    (test : tests q = true)
    (C : Cycle q.a q.b q.c xs ys zs)
    (H : 88 ≤ weight xs + weight ys + weight zs)
    (lx : weight xs ≤ q.ga) (ly : weight ys ≤ q.gb) (lz : weight zs ≤ q.gc) :
    q ∈ hard := by
  rw [tests] at test
  rcases Bool.or_eq_true_iff.mp test with h|h
  · exact of_decide_eq_true h
  exfalso
  have r := of_decide_eq_true h
  obtain ⟨f,g,h',i,j,l⟩ := r
  simp only [noFree,List.mem_cons,List.not_mem_nil,or_false] at cand
  rcases cand with a|a|a|a|a|a|a|a|a
  · obtain ⟨u,v,w⟩ := (show q.a=5 ∧ q.b=10 ∧ q.c=12 by simpa using a)
    rw [u,v,w] at C
    exact cannot lx ly lz H (D.w5_12_10 C.left) (WCap.flip D.w10_12_5 C.middle) (f a)
  · obtain ⟨u,v,w⟩ := (show q.a=6 ∧ q.b=9 ∧ q.c=12 by simpa using a)
    rw [u,v,w] at C
    exact cannot lx ly lz H (D.w6_12_9 C.left) (WCap.flip D.w9_12_6 C.middle) (g a)
  · obtain ⟨u,v,w⟩ := (show q.a=6 ∧ q.b=10 ∧ q.c=11 by simpa using a)
    rw [u,v,w] at C
    exact cannot lx ly lz H (D.w6_11_10 C.left) (WCap.flip D.w10_11_6 C.middle) (h' a)
  · obtain ⟨u,v,w⟩ := (show q.a=7 ∧ q.b=8 ∧ q.c=12 by simpa using a)
    rw [u,v,w] at C
    exact cannot lx ly lz H (D.w7_12_8 C.left) (WCap.flip D.w8_12_7 C.middle) (i a)
  · obtain ⟨u,v,w⟩ := (show q.a=7 ∧ q.b=9 ∧ q.c=11 by simpa using a)
    rw [u,v,w] at C
    exact cannot lx ly lz H (D.w7_11_9 C.left) (WCap.flip D.w9_11_7 C.middle) (j a)
  · obtain ⟨u,v,w⟩ := (show q.a=7 ∧ q.b=10 ∧ q.c=10 by simpa using a)
    rw [u,v,w] at C
    have := D.w7_10_10 C.left
    have := WCap.flip D.w10_10_7 C.middle
    have := D.w10_10_7 C.right
    omega
  · obtain ⟨u,v,w⟩ := (show q.a=8 ∧ q.b=8 ∧ q.c=11 by simpa using a)
    rw [u,v,w] at C
    exact cannot lx ly lz H (D.w8_11_8 C.left) (WCap.flip D.w8_11_8 C.middle) (l a)
  · obtain ⟨u,v,w⟩ := (show q.a=8 ∧ q.b=9 ∧ q.c=10 by simpa using a)
    rw [u,v,w] at C
    exact D.middle_case C H
  · obtain ⟨u,v,w⟩ := (show q.a=9 ∧ q.b=9 ∧ q.c=9 by simpa using a)
    rw [u,v,w] at C
    exact D.balanced_case C H

end H30.Dry

namespace H30
noncomputable section
open Finset H30.Finite
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s}
variable {r g t u k : Nat} {x y z v w : α}

theorem SharpProfile.weight_earned {hs : List Hit} (S : SharpProfile A B C hs) :
    weight hs ≤ earned 12 A B C := by
  have h := Finite.Projection.weight_le_three S.path
  rw [S.area] at h
  unfold earned
  omega

theorem Scene.no_free_cut (P : Scene 12 A B C)
    (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card)
    (zero : (spare 12 A B C).card = 0) (D : Dry.Core) :
    Budget.actual A B C ∈ Dry.hard := by
  obtain ⟨_,L⟩ := P.rot.rot.sorted_profile
  obtain ⟨_,M⟩ := P.sorted_profile
  obtain ⟨_,N⟩ := P.rot.sorted_profile
  have v := (P.classified ha hb (fun _ => by omega)).1
  have test := P.exhaustWith (predicate:=Dry.tests) ha hb (by rw [zero]; exact Dry.validated)
  exact D.restrict (P.no_free_cases ha hb zero) test (P.dry_cycle zero L M N)
    (P.dry_high zero L M N) (L.weight_earned.trans v.ga)
    (M.weight_earned.trans v.gb) (N.weight_earned.trans v.gc)

end
end H30
