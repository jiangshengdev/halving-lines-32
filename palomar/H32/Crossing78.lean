module
public import H32.SmallRanks78
@[expose] public section

/-! A split at one internal center on the common arc. At a full background,
a mixed center has one or two prefix transfers unless both participants
are free. We keep the correction for a double transfer. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s U V : Finset α} {A B C : Leg s} {x y z : α} {t j k : Nat}

namespace Leg
variable (D : Leg s)

def across78 (U V : Finset α) (k : Nat) :=
  D.mass (fun x y g => x ∈ U ∧ y ∈ V ∧ g=k)

theorem leave78 (U : Finset α) (k : Nat) (hj : j < D.len) :
    D.front U k j ≤ D.front U k (j+1) + D.atom (fun _ _ g => g=k) j ∧
    D.front U k (j+1) ≤ D.front U k j + D.atom (fun _ _ g => g=k) j := by
  by_cases h : ∃ x y, D.step j x y
  · obtain ⟨x,y,e⟩ := h
    rw [D.atom_step e]
    have := D.front_step e U k
    have l := hit_mono (show x ∈ U ∧ D.rank j y=k → D.rank j y=k from And.right)
    have r := hit_mono (show y ∈ U ∧ D.rank j y=k → D.rank j y=k from And.right)
    omega
  · rw [D.idle_front hj h,D.atom_idle h]; omega

theorem split_front78 (U V : Finset α) (k : Nat) (ht : t ≤ D.len) :
    D.front U k 0 + D.front V k D.len ≤ D.front U k t + D.front V k t + D.gate k := by
  let f := D.atom (fun _ _ g => g=k)
  have l := span.deficit (h:=D.front U k) (f:=f) (Nat.zero_le t)
    (fun j _ hj => (D.leave78 U k (hj.trans_le ht)).1)
  have r := along ht (fun j => D.front V k j ≤ D.front V k t + span t j f)
    (by simp) (by
      intro j lo hi p
      rw [span.succ lo]
      have e : D.front V k (j+1) ≤ D.front V k j + f j := (D.leave78 V k hi).2
      omega)
  change _ ≤ _ + span 0 D.len f
  rw [← span.join (Nat.zero_le _) ht]
  omega

theorem entrance78 (su : U ⊆ s) (a : D.front U 14 0 ≤ 1)
    (o : Outward D U) (ht : t ≤ D.len) (two : D.front U 16 t = 2)
    (empty : D.front V 15 0 = 0) (none : D.across78 U V 15 = 0)
    (d : Disjoint U V) : D.front V 15 t = 0 := by
  refine along (Nat.zero_le t) (fun i => D.front V 15 i = 0) empty ?_
  intro j _ jt v
  have jl : j < D.len := jt.trans_le ht
  by_cases h : ∃ x y, D.step j x y
  · obtain ⟨x,y,e⟩ := h
    have f := D.front_step e V 15
    by_cases g : y ∈ V ∧ D.rank j y = 15
    · have yn : y ∉ U := disjoint_left.mp d.symm g.1
      have xn : x ∉ U := by
        intro m
        have positive : 0 < D.across78 U V 15 := D.mass_pos.mpr ⟨j,x,y,e,m,g⟩
        omega
      have l := D.same_front su (D.domain e.2.1).1 xn 14 (t:=j)
        (by have := D.exchange e; have := g.2; omega)
      have r := D.same_front su (D.domain e.2.1).2 yn 15 g.2
      have small := Outward.monotone o 14 (Nat.zero_le _) jl.le
      have large := Outward.monotone o 16 jt.le ht
      simp only [Nat.reduceAdd] at l r
      omega
    · rw [hit_no g] at f; omega
  · rw [D.idle_front jl h,v]

end Leg

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem push_bound78 (lo : 13 ≤ k) :
    A.across78 (B.home 13) (C.home 13) k + (∑ z ∈ spare 13 A B C, A.push z k) ≤
      A.rev.exits (C.home 13) k + A.zz (spare 13 A B C) := by
  unfold Leg.push
  rw [A.sum_by_push (spare 13 A B C) (fun _ _ g => g=k),A.zz_internal]
  have ex : A.rev.exits (C.home 13) k =
      A.mass (fun x y g => y ∈ C.home 13 ∧ x ∉ C.home 13 ∧ g=k) :=
    A.mass_rev (fun x y g => x ∈ C.home 13 ∧ y ∉ C.home 13 ∧ g=k)
  rw [ex]
  unfold Leg.across78 Leg.internal Leg.mass
  rw [← span.add (Nat.zero_le _),← span.add (Nat.zero_le _)]
  apply span.mono (Nat.zero_le _)
  intro t _ _
  by_cases step : ∃ x y, A.step t x y
  · obtain ⟨x,y,e⟩ := step
    simp only [A.atom_step e]
    by_cases g : A.rank t y = k
    · by_cases hx : x ∈ B.home 13
      · have xv : x ∉ C.home 13 := disjoint_left.mp P.rot.disj hx
        have xz : x ∉ spare 13 A B C := fun h => (mem_spare.mp h).2.2.1 hx
        simp [hx,xv,xz,g]
      by_cases hz : x ∈ spare 13 A B C
      · have xv := (mem_spare.mp hz).2.2.2
        by_cases yv : y ∈ C.home 13
        · simp [hx,hz,xv,yv,g,hit]
        · have yz : y ∈ spare 13 A B C := mem_spare.mpr
            ⟨(A.domain e.2.1).2,(A.home_away e (lo.trans g.ge)).2,fun m => hx (P.right e m),yv⟩
          simp [hx,hz,xv,yv,yz,g]
      · simp [hx,hz,hit]
    · simp [g,hit]
  · simp [A.atom_idle step]

theorem central_bound78 (m : (spare 13 A B C).card = 2) :
    A.gate 15 + A.across78 (B.home 13) (C.home 13) 15 ≤
      A.front (B.home 13) 15 0 + A.front (C.home 13) 15 A.len + 1 +
      A.inside (B.home 13) 15 + A.inside (C.home 13) 15 := by
  have sub : spare 13 A B C ⊆ s := fun _ h => (mem_spare.mp h).1
  have z := P.toChain.zz_total sub
  rw [m] at z
  change _ = 1 at z
  have h := P.push_bound78 (k:=15) (by decide)
  have u := Outward.drop P.right 15
  have v := Outward.drop P.left 15
  rw [A.rev_front_start] at v
  rw [P.split_gate (k:=15) (by decide)]
  omega

end Frame78
end
end H30
