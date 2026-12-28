module
public import H32.Shift78
@[expose] public section

/-! Transfer the three no-free profiles to the gate-14 convention.
The prefix balance and conflict arguments adapt Sharp.DryScene. -/
namespace H30.Finite

structure DryCycle78 (a b c : Nat) (xs ys zs : List Hit) : Prop where
  left : Projection a (c-1) (b-1) none 0 xs
  middle : Projection b (a-1) (c-1) none 0 ys
  right : Projection c (b-1) (a-1) none 0 zs
  high : 99 ≤ weight xs + weight ys + weight zs
  first : Avoid (a-1) ys zs
  second : Avoid (b-1) zs xs
  third : Avoid (c-1) xs ys

end H30.Finite

namespace H30
noncomputable section
open Finset H30.Finite
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s}
variable {r g t u k : Nat} {x y z v w : α}

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem dry_balance78 (zero : (spare 13 A B C).card = 0)
    (lo : 13 ≤ k) (hi : k ≤ 29) (ht : t ≤ A.len) :
    (A.home 13).card + A.front (B.home 13) k t + A.front (C.home 13) k t = k := by
  have sub := union_subset (union_subset (A.home_sub 13) (B.home_sub 13)) (C.home_sub 13)
  have h := A.front_union (disjoint_sdiff_self_right : Disjoint
    (A.home 13 ∪ B.home 13 ∪ C.home 13) (spare 13 A B C)) k t
  unfold spare at zero
  rw [union_sdiff_of_subset sub,A.full t (by have := P.size;omega),
    A.front_union (disjoint_union_left.mpr ⟨P.rot.rot.disj.symm,P.rot.disj⟩),
    A.front_union P.disj,A.home_low ht lo,card_eq_zero.mp zero] at h
  simpa [Leg.front] using h.symm

theorem dry_conflict78 (zero : (spare 13 A B C).card = 0)
    {i j : Nat} (lo : 14 ≤ g) (hi : g ≤ 16)
    (u : A.cell (B.home 13) g i) (v : A.cell (C.home 13) g j) :
    (A.home 13).card+i+j ≠ g := by
  obtain ⟨t,ht,_,ut,ut'⟩ := A.cell_front (B.home_sub _) u
  obtain ⟨n,hn,_,vn,vn'⟩ := A.cell_front (C.home_sub _) v
  rcases le_total t n with le|le
  · have := Outward.monotone P.right (g-1) le hn
    have := P.dry_balance78 zero (k:=g-1) (by omega) (by omega) hn
    omega
  · have := Outward.monotone P.right (g+1) le ht
    have := P.dry_balance78 zero (k:=g+1) (by omega) (by omega) hn
    omega

theorem dry_avoid78 (zero : (spare 13 A B C).card = 0) (pos : 1 ≤ (A.home 13).card)
    {l n : List Hit} (L : SharpProfile78 A B C l) (N : SharpProfile78 B C A n) :
    Avoid ((A.home 13).card-1) (l.map decHit78) (n.map decHit78) := by
  intro h hm j jm hl jr lo hi eq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp jm
  simp only [decHit78] at hl jr lo hi eq ⊢
  have left := L.first x hx hl (by unfold wide;omega)
  have right := N.second y hy jr (by unfold wide;omega)
  rw [show y.g = x.g by omega] at right
  have := P.dry_conflict78 zero (by omega) (by omega) left right
  omega

theorem dry_pay78 (zero : (spare 13 A B C).card = 0)
    {hs : List Hit} (p : SharpProfile78 A B C hs) :
    win78 A B C ≤ weight (hs.map decHit78) := by
  obtain ⟨g,c,h⟩ := P.group78 p
  have s := g.size
  rw [zero] at s
  unfold win78
  rw [c,List.length_eq_zero_iff.mp s,weight_down78]
  exact (min_le_right _ _).trans (by exact le_trans (le_of_eq (Nat.add_zero _)) h)

theorem dry_cycle78 (zero : (spare 13 A B C).card = 0)
    (a : 1 ≤ (A.home 13).card) (b : 1 ≤ (B.home 13).card) (c : 1 ≤ (C.home 13).card) :
    ∃ xs ys zs, DryCycle78 (A.home 13).card (B.home 13).card (C.home 13).card xs ys zs := by
  have z1 : (spare 13 B C A).card = 0 := by rw [spare_rot];exact zero
  have z2 : (spare 13 C A B).card = 0 := by rw [spare_rot];exact z1
  obtain ⟨xs,L⟩ := P.rot.rot.sorted_profile78
  obtain ⟨ys,M⟩ := P.sorted_profile78
  obtain ⟨zs,N⟩ := P.rot.sorted_profile78
  refine ⟨_,_,_,L.path.down78 c b,M.path.down78 a c,N.path.down78 b a,?_,
    P.dry_avoid78 zero a M N,P.rot.dry_avoid78 z1 b N L,P.rot.rot.dry_avoid78 z2 c L M⟩
  have h := P.target78
  rw [zero] at h
  simp only at h
  have := P.rot.rot.dry_pay78 z2 L
  have := P.dry_pay78 zero M
  have := P.rot.dry_pay78 z1 N
  omega

end Frame78
end
end H30
