module
public import H32.Corner78
@[expose] public section

/-! The two free ranks are forced without any permutation table. For seven
active labels in a background of thirteen the row estimate already gives
fifteen internal band events. At equality neither charge can be truncated. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s U Z : Finset α} {A B C : Leg s} {x y z : α} {t : Nat}

namespace Leg
variable (D : Leg s)

theorem prior_pre78 (U : Finset α) (rel : D.R t y z) : D.prior U t y ≤ D.prior U t z :=
  card_le_card fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,D.trans (mem_filter.mp hx).2 rel⟩

end Leg

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem two_ranks78 (m : (spare 13 A B C).card = 2)
    (a : (A.home 13).card = 13) (b : (B.home 13).card = 7)
    (l : C.inside (B.home 13) 13 = 0) (w : 29 ≤ win78 A B C) :
    ∀ z ∈ spare 13 A B C, A.prior (B.home 13) 0 z ≤ 2 := by
  have sub : spare 13 A B C ⊆ s := fun _ h => (mem_spare.mp h).1
  obtain ⟨y,hy,i⟩ := A.vector_index (j:=1) sub (by omega)
  have cap := P.cap_sum78 a l (by rw [m,b];change 21+7*2 ≤ win78 A B C + 6;omega) hy
  intro z hz
  by_cases last : A.prior (spare 13 A B C) 0 z = 1
  · have h := A.prior_inj sub 0 hz hy (last.trans i.symm)
    rw [h];omega
  have j := A.prior_bound hz 0
  have rel := (A.prior_cmp sub hz hy (t:=0)).mp (by omega)
  have := A.prior_pre78 (B.home 13) rel
  omega

structure Narrow78 (A B C : Leg s) : Prop where
  front : A.front (B.home 13) 16 0 ≤ 2
  event : ∀ {t x y}, A.step t x y → x ∈ B.home 13 → y ∈ B.home 13 → A.rank t y = 15 →
    A.prior (B.home 13) 0 x = 0 ∧ A.prior (B.home 13) 0 y = 1

theorem narrow78 (m : (spare 13 A B C).card = 2)
    (a : (A.home 13).card = 13)
    (cap : ∀ z ∈ spare 13 A B C, A.prior (B.home 13) 0 z ≤ 2) :
    Narrow78 A B C := by
  have sub : spare 13 A B C ⊆ s := fun _ h => (mem_spare.mp h).1
  constructor
  · by_contra! large
    have all : A.front (spare 13 A B C) 16 0 = (spare 13 A B C).card := by
      apply A.all_low
      intro z hz
      have cr := cap z hz
      rw [A.prior_eq (B.home_sub _) (sub hz)] at cr
      by_contra! n
      have := A.front_mono (B.home 13) 0 n
      omega
    have := P.balance (k:=16) (by decide) (by decide) (Nat.zero_le _)
    omega
  · intro t x y e hx hy g
    have init := A.prior_lt hx (A.before e (Nat.zero_le _))
    have existsZ : ∃ z ∈ spare 13 A B C, A.R t y z := by
      by_contra! none
      have all : A.front (spare 13 A B C) 15 t = (spare 13 A B C).card := by
        apply A.all_low
        intro z hz
        have ne : z ≠ y := fun eq => (mem_spare.mp hz).2.2.1 (eq.symm ▸ hy)
        have lt := (A.total t (sub hz) (B.home_sub _ hy) ne).resolve_right (none z hz)
        have := A.rank_lt lt
        omega
      have pos := A.prior_lt hx e.2.1
      rw [A.prior_eq (B.home_sub _) (B.home_sub _ hy),g] at pos
      have := P.balance (k:=15) (by decide) (by decide) e.1.le
      omega
    obtain ⟨z,hz,rel⟩ := existsZ
    have pre := Outward.precedes P.right hy (mem_spare.mp hz).2.2.1 (Nat.zero_le _) e.1.le rel
    have := A.prior_lt hy pre
    have := cap z hz
    omega

end Frame78

namespace Frame78.Narrow78
variable (n : Narrow78 A B C)
include n

theorem inside : A.inside (B.home 13) 15 ≤ 1 := by
  unfold Leg.inside Leg.internal
  rw [A.mass_card]
  apply card_le_one.mpr
  rintro ⟨x,y⟩ p ⟨u,v⟩ q
  obtain ⟨t,e,hx,hy,g⟩ := A.mem_edges.mp p
  obtain ⟨t',e',hu,hv,g'⟩ := A.mem_edges.mp q
  have r := n.event e hx hy g
  have r' := n.event e' hu hv g'
  exact Prod.ext (A.prior_inj (B.home_sub _) 0 hx hu (r.1.trans r'.1.symm))
    (A.prior_inj (B.home_sub _) 0 hy hv (r.2.trans r'.2.symm))

theorem at_hit (o : Outward A (B.home 13)) (e : A.step t x y)
    (hx : x ∈ B.home 13) (hy : y ∈ B.home 13) (g : A.rank t y = 15) :
    A.front (B.home 13) 14 t = 0 ∧ A.front (B.home 13) 16 t = 2 := by
  have p := Outward.monotone o 16 (Nat.zero_le _) e.1.le
  have hi := n.front
  have l := A.inc_front (B.home_sub _) hx 14 (t:=t) (by have := A.exchange e; omega)
  have r := A.inc_front (B.home_sub _) hy 15 g
  simp only [Nat.reduceAdd] at l r
  omega

end Frame78.Narrow78
end
end H30
