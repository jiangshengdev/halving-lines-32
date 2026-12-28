module

public import Sharp.CasesPrep

@[expose] public section

/-! Additional invariants may be tested on the same sorted triples and
low-gate allocations, without assuming that any candidate is realized. -/
namespace H30.Budget
def examWith (predicate : Active → Bool) (m : Nat) : Bool :=
  forLE 12 fun a =>
  forLE 12 fun b =>
  let c := 27-m-a-b
  if a ≤ b ∧ b ≤ c ∧ c ≤ 12 then
    forLE (2-m) fun ae =>
    forLE (2-m-ae) fun af =>
    forLE (2-m-ae-af) fun be =>
    forLE (2-m-ae-af-be) fun bf =>
    forLE (2-m-ae-af-be-bf) fun ce =>
    forLE (2-m-ae-af-be-bf-ce) fun cf =>
    predicate (snapshot m a b c ae af be bf ce cf)
  else true

theorem exhaustWith {predicate : Active → Bool} {m a b c ae af be bf ce cf : Nat} (ok : examWith predicate m = true)
    (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ 12) (n : a+b+c+m = 27)
    (u : m+ae+af+be+bf+ce+cf ≤ 2) :
    predicate (snapshot m a b c ae af be bf ce cf) = true := by
  have p := forLE_true (forLE_true ok (show a ≤ 12 by omega)) (show b ≤ 12 by omega)
  dsimp only at p
  rw [show 27-m-a-b = c by omega, ite_eq_left ⟨h₁,h₂,h₃⟩] at p
  have r₁ := forLE_true p (show ae ≤ _ by omega)
  have r₂ := forLE_true r₁ (show af ≤ _ by omega)
  have r₃ := forLE_true r₂ (show be ≤ _ by omega)
  have r₄ := forLE_true r₃ (show bf ≤ _ by omega)
  have r₅ := forLE_true r₄ (show ce ≤ _ by omega)
  exact forLE_true r₅ (show cf ≤ _ by omega)

end H30.Budget

namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

namespace Scene
variable (P : Scene 12 A B C)
include P

theorem exhaustWith {predicate : Budget.Active → Bool}
    (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card)
    (ok : Budget.examWith predicate (spare 12 A B C).card = true) :
    predicate (Budget.actual A B C) = true := by
  have n := P.population
  have u := P.budget
  unfold used innerLow at u
  exact Budget.exhaustWith ok ha hb P.rot.rot.cap n (by omega)

end Scene
end
end H30
