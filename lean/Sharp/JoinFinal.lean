module

public import Sharp.JoinGlobal

@[expose] public section

/-!
All positive free counts are excluded once the explicit projection and
alignment obligations are discharged. The five terminal scalar bounds
are separate from the 50 earlier boxes.
-/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

open Join

namespace Scene
variable (P : Scene 12 A B C)
include P

theorem no_positive (bands : Budget.Bands s) (small : smallOK)
    (aligned : selectedOK) (final : terminalOK)
    (bound : total3 A B C 12 + A.volume 12 + B.volume 12 + C.volume 12 ≤ 144)
    (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card)
    (pos : 0 < (spare 12 A B C).card) : False := by
  obtain ⟨q,mq,v⟩ := P.free_cases ha hb pos bands
  have sat := P.free_tight ha hb pos bands
  obtain ⟨_,ta,tb,_⟩ := P.tight_bands bound sat
  have check := List.all_eq_true.mp end_checked q mq
  simp only [verifyEnd,Bool.and_eq_true,beq_iff_eq] at check
  obtain ⟨⟨⟨⟨⟨c,a0⟩,b0⟩,lookA⟩,lookB⟩,last⟩ := check
  rw [← v.count,← v.a,← v.b,← v.af] at lookA
  rw [← v.count,← v.a,← v.b,← v.be] at lookB
  have lower := P.pair_gain small aligned bands (v.c.trans c) (v.ae.trans a0) (v.bf.trans b0)
    pos ta tb sat lookA lookB v.lower_a v.lower_b
  have upper := P.rot.last_group final bands tb ta
  have y := P.rot.second_vector
  have x := P.rot.vector_mem
  rw [spare_rot 12 A B C] at upper y x
  rw [y] at lower
  rw [← v.c,← v.count] at last
  have z := List.all_eq_true.mp last _ x
  simp only [endpoint,decide_eq_true_eq] at z
  rw [← v.c,← v.b,← v.a,← v.ce,← v.cf,← v.af,← v.be,← v.count] at z
  omega

theorem remaining (bands : Budget.Bands s) (small : smallOK)
    (aligned : selectedOK) (final : terminalOK)
    (bound : total3 A B C 12 + A.volume 12 + B.volume 12 + C.volume 12 ≤ 144)
    (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card) :
    (spare 12 A B C).card = 0 ∧
      ((A.home 12).card,(B.home 12).card,(C.home 12).card) ∈ Budget.noFree := by
  have zero := Nat.eq_zero_of_not_pos (P.no_positive bands small aligned final bound ha hb)
  exact ⟨zero,P.no_free_cases ha hb zero⟩

end Scene
end
end H30
