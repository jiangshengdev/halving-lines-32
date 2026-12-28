module
public import H32.Sew78
public import Sharp.Entry
@[expose] public section

/-! Recover the three gate counts on an actual window by identifying
every order, including each endpoint. -/
namespace H30
noncomputable section
open Finset Sew78
variable {α : Type} {s : Finset α} {A B C : Leg s}

theorem Leg.same_mass78 (D E : Leg s) (len : D.len=E.len)
    (same : ∀ t, t≤E.len → ∀ x y, D.R t x y ↔ E.R t x y)
    (F : α → α → Nat → Prop) : D.mass F = E.mass F := by
  unfold Leg.mass
  rw [len]
  apply span.ext (Nat.zero_le _)
  intro t _ ht
  have rankEq (y : α) : D.rank t y=E.rank t y := by
    unfold Leg.rank Word.rank
    apply congrArg Finset.card
    ext x
    rw [Word.mem_below,Word.mem_below]
    exact same t ht.le x y
  unfold Leg.atom
  apply hit_ext
  simp only [Leg.step,len,rankEq,same t ht.le,same (t+1) ht]

theorem Chain.reclose78 (K : Chain A B C) (size : 2≤s.card) :
    ∃ (w : Sweep s) (W : Window w.L), ∀ i, w.gates W i = total3 A B C i := by
  let H := half K size
  let w := H.word
  have period : w.L=A.len+B.len+C.len := rfl
  let W : Window w.L := ⟨0,A.len,A.len+B.len,Nat.zero_le _,by omega,by omega⟩
  have firstHalf (t : Nat) (h : t≤w.L) (x y : α) :
      w.R t x y ↔ path A B C t x y := H.first_half h x y
  have a : ∀ F, (w.leg₀ W).mass F = A.mass F := by
    apply Leg.same_mass78
    · change A.len-0=A.len
      omega
    intro t ht x y
    unfold Leg.R
    rw [(w.leg₀ W).forward_stamp rfl]
    change w.R (0+t) x y ↔ A.R t x y
    rw [Nat.zero_add,firstHalf t (by omega),Sew78.first ht]
  have b : ∀ F, (w.leg₁ W).mass F = B.mass F := by
    apply Leg.same_mass78
    · change A.len+B.len+w.L-(A.len+w.L)=B.len
      omega
    intro t ht x y
    unfold Leg.R
    rw [(w.leg₁ W).forward_stamp rfl]
    change w.R (A.len+w.L+t) x y ↔ B.R t x y
    rw [show A.len+w.L+t=A.len+t+w.L by omega,w.antipode,
      firstHalf (A.len+t) (by omega),Sew78.second K ht]
  have c : ∀ F, (w.leg₂ W).mass F = C.mass F := by
    apply Leg.same_mass78
    · change 0+w.L-(A.len+B.len)=C.len
      omega
    intro t ht x y
    unfold Leg.R
    rw [(w.leg₂ W).forward_stamp rfl]
    change w.R (A.len+B.len+t) x y ↔ C.R t x y
    rw [firstHalf (A.len+B.len+t) (by omega),Sew78.third K ht]
  refine ⟨w,W,fun i => ?_⟩
  rw [← w.all_gates]
  unfold total3 Leg.gate Leg.count
  rw [a,b,c]

end
end H30
