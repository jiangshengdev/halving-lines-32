module

public import Sharp.Balance
public import Sharp.Core
public import Sharp.W11
public import Sharp.BoxVerified
public import Sharp.LargeEleven
public import Sharp.LocalSmallDone
public import Sharp.AlignVerified

@[expose] public section

/-! The remaining obligations of size twelve consist of the last
ordinary box and the three direct and two weighted terminal rectangles.
The middle table is shared by four of those six proofs. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}


theorem Scene.zero_excluded (P : Scene 12 A B C)
    (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card)
    (z : (spare 12 A B C).card = 0) : False :=
  P.no_free_small ha hb z Cert.core Cert.w11left Cert.w11mid

theorem Cert.through_eleven (w : Budget.Box) (mem : w ∈ Budget.boxes) (le : w.k ≤ 11) :
    w.Sound := by
  rcases le.eq_or_lt with eq|lt
  · exact fun {_} => eleven w mem eq
  · exact fun {_} => small_boxes w mem (by omega)

def LastBox : Budget.Box := ⟨12,7,7,0,1,[9],[9],47⟩

theorem last_check : Budget.boxes.all (fun w => decide (w.k ≤ 11 ∨ w = LastBox)) = true := by
  decide +kernel

theorem all_boxes (single : LastBox.Sound) : ∀ w ∈ Budget.boxes, w.Sound := by
  intro w m
  rcases of_decide_eq_true (List.all_eq_true.mp last_check w m) with le|rfl
  · exact fun {_} => Cert.through_eleven w m le
  · exact single

theorem prepared (single : LastBox.Sound) (terminal : Join.terminalOK) : Ledger :=
  ⟨Cert.core,Cert.w11left,Cert.w11mid,all_boxes single,Join.small_verified,
    Align.Check.selected_ok,terminal⟩

end
end H30
