module

public import Sharp.DryCut
public import Sharp.DryTwelve

@[expose] public section

/-! The large-state weight computations reduce to two 11-label instances,
both with two low swaps on just one side. No 12-label calculation is needed. -/
namespace H30.Scene
noncomputable section
open Finset H30.Finite Dry Budget
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

theorem no_free_last (P : Scene 12 A B C)
    (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card)
    (zero : (spare 12 A B C).card = 0) (D : Dry.Core) :
    ∃ zs, SharpProfile B C A zs ∧ 44 ≤ weight zs ∧ (C.home 12).card = 11 ∧
      (((B.home 12).card = 9 ∧ (A.home 12).card = 7) ∨
       ((B.home 12).card = 8 ∧ (A.home 12).card = 8)) ∧
      ((B.inside (C.home 12) 12 = 0 ∧ A.inside (C.home 12) 12 = 2) ∨
       (B.inside (C.home 12) 12 = 2 ∧ A.inside (C.home 12) 12 = 0)) := by
  obtain ⟨xs,L⟩ := P.rot.rot.sorted_profile
  obtain ⟨ys,M⟩ := P.sorted_profile
  obtain ⟨zs,N⟩ := P.rot.sorted_profile
  have v := (P.classified ha hb (fun _ => by omega)).1
  have h := P.no_free_cut ha hb zero D
  have high := P.dry_high zero L M N
  have cycle := P.dry_cycle zero L M N
  simp only [Dry.hard,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with u|u|u|u|u <;> rw [u] at v
  · have t := P.rot.dry_twelve (by rw [spare_rot];exact zero) v.b v.c v.a v.ce v.cf
    have x := Projection.weight_le_three N.path
    rw [N.area] at x
    rw [v.a,v.b,v.c] at cycle
    have p := D.w7_12_8 cycle.left
    have q := WCap.flip D.w8_12_7 cycle.middle
    omega
  all_goals
    have l := L.weight_earned.trans v.ga
    have m := M.weight_earned.trans v.gb
    dsimp only at l m
    refine ⟨zs,N,by omega,v.c,?_,?_⟩
  all_goals first | exact Or.inl ⟨v.b,v.a⟩ | exact Or.inr ⟨v.b,v.a⟩ |
    exact Or.inl ⟨v.ce,v.cf⟩ | exact Or.inr ⟨v.ce,v.cf⟩

theorem no_free_small (P : Scene 12 A B C)
    (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card)
    (zero : (spare 12 A B C).card = 0) (D : Dry.Core)
    (left : WCap 11 9 7 43) (mid : WCap 11 8 8 43) : False := by
  obtain ⟨zs,N,high,k,h,_⟩ := P.no_free_last ha hb zero D
  have p := N.path
  rcases h with ⟨b,a⟩|⟨b,a⟩ <;> rw [k,b,a] at p
  · exact (Nat.not_le_of_gt high) (left p)
  · exact (Nat.not_le_of_gt high) (mid p)

end
end H30.Scene
