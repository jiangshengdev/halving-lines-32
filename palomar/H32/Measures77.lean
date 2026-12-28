module
public import H32.Word77
public import H32.Lower77
public import FromSweep
@[expose] public section

/-! Two changes of counting convention. Only the first concerns point
sets. The second is an equivalence between two combinatorial models. -/
namespace H32
open H30 H30.Literal Finset
open scoped Classical

theorem ordered_pairs_eq (s : Finset Point) (gp : GeneralPosition s) :
    (s.offDiag.filter (fun p => Balanced s p.1 p.2)).card = 2*(lines s).card := by
  obtain ⟨f⟩ := shear_exists s
  let w := (f.schedule gp).word
  have h := w.double_forward (Balanced s) (balanced_symm s)
  rw [oriented_count gp w]
  omega

theorem same_counts :
    {p : Nat | ∃ q : List Nat, q.length = 496 ∧
      (∀ x < 32, pos 32 q 496 x + x = 31) ∧ q.count 16 = p} =
    {p : Nat | ∃ (β : Type) (a : Finset β) (u : Sweep a),
      a.card = 32 ∧ u.count (fun g => g=16) = p} := by
  ext p
  constructor
  · rintro ⟨q,size,rev,rfl⟩
    have V : Reversal 32 q := by
      refine ⟨by omega,by omega,?_⟩
      intro x hx
      rw [size]
      have := rev x hx
      omega
    obtain ⟨u,eq⟩ := to_sweep V
    exact ⟨Nat,range 32,u,card_range 32,eq 16⟩
  · rintro ⟨β,a,u,size,rfl⟩
    obtain ⟨q,V,cnt⟩ := from_sweep u (by omega)
    rw [size] at V
    have sz : q.length = 496 := by have := V.minimal; omega
    refine ⟨q,sz,?_,cnt 16⟩
    intro x hx
    have := V.finish x hx
    rw [sz] at this
    omega

end H32
