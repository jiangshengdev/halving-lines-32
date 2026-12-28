module

public import Sharp.CasesExhaust
public import Sharp.BudgetCheck

@[expose] public section

/-! Terminal budget classification. The case without free labels uses
only the analytic row bound. In positive free cardinality the 50 local
bounds are explicit hypotheses, isolated in Budget.Bands. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}


namespace Budget

theorem active_saturated {q : Active} (m : q ∈ active) :
    q.m + q.ae + q.af + q.be + q.bf + q.ce + q.cf = 2 := by
  have h : active.all (fun p => p.m + p.ae + p.af + p.be + p.bf + p.ce + p.cf == 2) = true :=
    by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp h q m)

end Budget

namespace Scene
variable (P : Scene 12 A B C)
include P

theorem classified (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card)
    (bands : 0 < (spare 12 A B C).card → Budget.Bands s) :
    (Budget.actual A B C).realized A B C ∧ Budget.keep (Budget.actual A B C) = true := by
  have u := P.budget
  unfold used innerLow at u
  have tab := Budget.exhaust
    (ae:=C.inside (A.home 12) 12) (af:=B.inside (A.home 12) 12)
    (be:=A.inside (B.home 12) 12) (bf:=C.inside (B.home 12) 12)
    (ce:=B.inside (C.home 12) 12) (cf:=A.inside (C.home 12) 12)
    (Budget.verified P.few) ha hb P.rot.rot.cap P.population (by omega)
  simp only [Budget.examine,Bool.and_eq_true] at tab
  obtain ⟨⟨⟨a,b⟩,c⟩,test⟩ := tab
  have A₁ := P.rot.rot.group_estimate
    (by rw [spare_rot,spare_rot]; exact bands)
    (by rw [spare_rot,spare_rot]; exact a)
  have B₁ := P.group_estimate bands b
  have C₁ := P.rot.group_estimate
    (by rw [spare_rot]; exact bands) (by rw [spare_rot]; exact c)
  rw [spare_rot,spare_rot] at A₁
  rw [spare_rot] at C₁
  have v : (Budget.actual A B C).realized A B C :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,A₁,B₁,C₁,P.total_earned⟩
  have enough := P.total_earned.trans (Nat.add_le_add (Nat.add_le_add A₁ B₁) C₁)
  split at test
  · exact ⟨v,test⟩
  · rename_i bad
    exact (bad enough).elim

theorem no_free_cases (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card) (zero : (spare 12 A B C).card = 0) :
    ((A.home 12).card,(B.home 12).card,(C.home 12).card) ∈ Budget.noFree := by
  have k := (P.classified ha hb (fun p => by omega)).2
  rw [Budget.keep,ite_eq_left (show (Budget.actual A B C).m = 0 from zero)] at k
  exact of_decide_eq_true k

theorem free_cases (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card)
    (pos : 0 < (spare 12 A B C).card) (bands : Budget.Bands s) :
    ∃ q ∈ Budget.active, q.realized A B C := by
  obtain ⟨v,k⟩ := P.classified ha hb (fun _ => bands)
  rw [Budget.keep,ite_eq_right (show (Budget.actual A B C).m ≠ 0 from Nat.ne_of_gt pos)] at k
  exact ⟨_,of_decide_eq_true k,v⟩

theorem free_tight (ha : (A.home 12).card ≤ (B.home 12).card)
    (hb : (B.home 12).card ≤ (C.home 12).card)
    (pos : 0 < (spare 12 A B C).card) (bands : Budget.Bands s) :
    12 + (spare 12 A B C).card + used 12 A B C = 14 := by
  obtain ⟨q,m,v⟩ := P.free_cases ha hb pos bands
  unfold used innerLow
  rw [v.count,v.ae,v.af,v.be,v.bf,v.ce,v.cf]
  have := Budget.active_saturated m
  omega

end Scene
end
end H30
