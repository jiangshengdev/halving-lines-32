module
public import H32.Thin248
@[expose] public section

/-! The 248 lower bound on the first eleven gates leaves at most one
unit across all six low counts and the spare population together. -/
namespace H30.Budget78

def Case.one248 (q : Case) : Bool := decide (q.m+q.e+q.f+q.g+q.h+q.i+q.j ≤ 1)

def Case.triple248 (q : Case) : Bool :=
  decide (q.m=0 ∧
    ((q.a=8 ∧ q.b=10 ∧ q.c=11 ∧ price q.a q.c q.b q.m q.e q.f ≤ 24) ∨
     (q.a=9 ∧ q.b=9 ∧ q.c=11) ∨ (q.a=9 ∧ q.b=10 ∧ q.c=10)))

def oneCases248 := (cases 0 ++ cases 1).filter Case.one248
def oneKept248 := (kept 0 ++ kept 1).filter Case.one248

set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem lengths248 : oneCases248.length = 114 ∧ oneKept248.length = 21 := by
  decide +kernel

theorem triples248 : oneKept248.all Case.triple248 = true := by decide +kernel

end H30.Budget78

namespace H30
open Budget78
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

theorem Frame78.triple248 (P : Frame78 13 A B C) (l : (A.home 13).card ≤ (B.home 13).card)
    (r : (B.home 13).card ≤ (C.home 13).card) (few : (spare 13 A B C).card + used 13 A B C ≤ 1) :
    (spare 13 A B C).card = 0 ∧
    (((A.home 13).card=8 ∧ (B.home 13).card=10 ∧ (C.home 13).card=11 ∧ win78 C A B ≤ 24) ∨
     ((A.home 13).card=9 ∧ (B.home 13).card=9 ∧ (C.home 13).card=11) ∨
     ((A.home 13).card=9 ∧ (B.home 13).card=10 ∧ (C.home 13).card=10)) := by
  have member : record78 A B C ∈ oneKept248 := by
    have k := P.kept78 l r
    refine List.mem_filter.mpr ⟨List.mem_append.mpr ?_,?_⟩
    · rcases show (spare 13 A B C).card=0 ∨ (spare 13 A B C).card=1 by omega with h|h
      · rw [h] at k
        exact .inl k
      · rw [h] at k
        exact .inr k
    · unfold used innerLow at few
      unfold Case.one248
      apply decide_eq_true
      dsimp only [record78]
      omega
  have facts := List.all_eq_true.mp triples248 _ member
  unfold Case.triple248 at facts
  have decoded := of_decide_eq_true facts
  dsimp only [record78] at decoded
  obtain ⟨m,sz⟩ := decoded
  refine ⟨m,?_⟩
  rcases sz with ⟨a,b,c,t⟩|h
  · have k := P.rot.rot.win_row78
    rw [spare_rot 13 B C A,spare_rot 13 A B C] at k
    exact .inl ⟨a,b,c,k.trans t⟩
  · exact .inr h

end
end H30
