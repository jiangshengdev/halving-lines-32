module
public import H32.Ledger78
@[expose] public section

/-! Kernel checks of the numerical selection only. The 91 proposed prices
remain a separate hypothesis of the reduction from a sweep. -/
namespace H30.Budget78

set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def Case.balanced (q : Case) : Bool :=
  decide (q.m=0 ∧ q.a=9 ∧
    ((q.b=9 ∧ q.c=11 ∧ q.left ≤ 29 ∧ q.mid ≤ 29 ∧ q.right ≤ 41) ∨
     (q.b=10 ∧ q.c=10 ∧ q.left ≤ 30 ∧ q.mid ≤ 35 ∧ q.right ≤ 35)))

structure Residual where
  q : Case
  l : Nat
  r : Nat
  t : Nat
  deriving DecidableEq, Repr

def Case.residual (q : Case) : Residual := ⟨q,q.left,q.mid,q.right⟩

def listed : Nat → List Residual
  | 1 => [⟨⟨5,10,13,1,0,0,2,0,0,0⟩,14,42,60⟩,
    ⟨⟨8,10,10,1,0,0,1,0,0,1⟩,30,43,43⟩]
  | 2 => [⟨⟨5,9,13,2,0,0,0,0,0,1⟩,19,39,73⟩,
    ⟨⟨5,9,13,2,0,0,0,0,1,0⟩,19,39,73⟩,
    ⟨⟨5,9,13,2,0,0,1,0,0,0⟩,19,43,70⟩,
    ⟨⟨6,8,13,2,0,0,0,0,0,1⟩,24,34,75⟩,
    ⟨⟨6,8,13,2,0,0,0,0,1,0⟩,24,34,75⟩,
    ⟨⟨6,8,13,2,0,0,1,0,0,0⟩,24,37,72⟩,
    ⟨⟨6,8,13,2,0,1,0,0,0,0⟩,25,34,72⟩,
    ⟨⟨6,9,12,2,0,0,1,0,0,0⟩,24,43,64⟩,
    ⟨⟨7,7,13,2,0,0,0,0,0,1⟩,29,29,75⟩,
    ⟨⟨7,7,13,2,0,0,0,0,1,0⟩,29,29,75⟩,
    ⟨⟨7,7,13,2,0,0,1,0,0,0⟩,29,31,73⟩,
    ⟨⟨7,7,13,2,0,1,0,0,0,0⟩,31,29,73⟩,
    ⟨⟨7,8,12,2,0,0,1,0,0,0⟩,29,37,65⟩]
  | 3 => [⟨⟨4,9,13,3,0,0,0,0,0,0⟩,18,48,80⟩,
    ⟨⟨5,8,13,3,0,0,0,0,0,0⟩,24,42,82⟩,
    ⟨⟨6,7,13,3,0,0,0,0,0,0⟩,30,36,83⟩,
    ⟨⟨6,8,12,3,0,0,0,0,0,0⟩,30,42,74⟩,
    ⟨⟨7,7,12,3,0,0,0,0,0,0⟩,36,36,75⟩,
    ⟨⟨7,8,11,3,0,0,0,0,0,0⟩,36,42,66⟩]
  | _ => []

theorem size : ((List.range 14).flatMap book).length = 91 := by decide +kernel

theorem selected0 : (after 0).length = 168 ∧ (after 0).all Case.balanced = true := by
  decide +kernel

theorem selected1 : (after 1).length = 2 ∧ (after 1).map Case.residual = listed 1 := by
  decide +kernel

theorem selected2 : (after 2).length = 13 ∧ (after 2).map Case.residual = listed 2 := by
  decide +kernel

theorem selected3 : (after 3).length = 6 ∧ (after 3).map Case.residual = listed 3 := by
  decide +kernel

theorem selection {m : Nat} {q : Case} (few : m ≤ 3) (kept : q ∈ after m) :
    q.balanced = true ∨ q.residual ∈ listed m := by
  have cases : m=0 ∨ m=1 ∨ m=2 ∨ m=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact .inl (List.all_eq_true.mp selected0.2 _ kept)
  · exact .inr (selected1.2 ▸ List.mem_map_of_mem kept)
  · exact .inr (selected2.2 ▸ List.mem_map_of_mem kept)
  · exact .inr (selected3.2 ▸ List.mem_map_of_mem kept)

theorem tight {m : Nat} {q : Case} (few : m ≤ 3) (kept : q.residual ∈ listed m) :
    1 ≤ q.m ∧ q.m+q.e+q.f+q.g+q.h+q.i+q.j = 3 := by
  have check : ((List.range 4).flatMap listed).all (fun r =>
     decide (1 ≤ r.q.m ∧ r.q.m+r.q.e+r.q.f+r.q.g+r.q.h+r.q.i+r.q.j = 3)) = true := by
    decide +kernel
  have mem : q.residual ∈ (List.range 4).flatMap listed :=
    List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),kept⟩
  exact of_decide_eq_true (List.all_eq_true.mp check _ mem)

end H30.Budget78

namespace H30
open Budget78
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

def residual78 (A B C : Leg s) :=
  (record78 A B C).balanced = true ∨
  ((record78 A B C).residual ∈ listed (spare 13 A B C).card ∧
    1 ≤ (spare 13 A B C).card ∧ (spare 13 A B C).card + used 13 A B C = 3)

theorem Word.selection78 (w : Sweep s) (n : s.card = 32) (ub : H32.Retain.Thirty α)
    (z : Paid) (high : 78 ≤ w.count (fun g => g=16)) :
    ∃ (T : Trim w) (D E F : Leg T.core), Frame78 13 D E F ∧ residual78 D E F ∧
      win78 F D E ≤ (record78 D E F).left ∧ win78 D E F ≤ (record78 D E F).mid ∧
      win78 E F D ≤ (record78 D E F).right := by
  obtain ⟨T,D,E,F,t,m,r,g⟩ := w.ledger78 n ub z high
  refine ⟨T,D,E,F,t,?_,g⟩
  rcases selection m r with a|b
  · exact .inl a
  · have h := Budget78.tight m b
    refine .inr ⟨b,h.1,?_⟩
    unfold used innerLow
    unfold record78 at h
    dsimp only at h
    omega

end
end H30
