module
public import H32.Row78
@[expose] public section

/-! The first exhaustive count at the 78 threshold. All six directed
low counts are retained. No permutation table enters this computation. -/
namespace H30.Budget78

structure Case where
  a : Nat
  b : Nat
  c : Nat
  m : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  i : Nat
  j : Nat
  deriving DecidableEq, Repr

def Case.need (q : Case) : Nat :=
  match q.m with
  | 0 => 99
  | 1 => 116
  | 2 => 131
  | _ => 144

def Case.rows (q : Case) : Nat :=
  price q.a q.c q.b q.m q.e q.f +
  price q.b q.a q.c q.m q.g q.h +
  price q.c q.b q.a q.m q.i q.j

def Case.possible (q : Case) : Bool :=
  decide ((q.a=13 → q.g=0 ∧ q.j=0) ∧ (q.b=13 → q.i=0 ∧ q.f=0) ∧
    (q.c=13 → q.e=0 ∧ q.h=0) ∧ q.need ≤ q.rows)

def arrangements (a b c m : Nat) : List Case :=
  (List.range (4-m)).flatMap fun e =>
  (List.range (4-m-e)).flatMap fun f =>
  (List.range (4-m-e-f)).flatMap fun g =>
  (List.range (4-m-e-f-g)).flatMap fun h =>
  (List.range (4-m-e-f-g-h)).flatMap fun i =>
  (List.range (4-m-e-f-g-h-i)).map fun j =>
    ⟨a,b,c,m,e,f,g,h,i,j⟩

def cases (m : Nat) : List Case :=
  (List.range 14).flatMap fun a =>
    (List.range 14).flatMap fun b =>
      let c := 29-m-a-b
      if a ≤ b ∧ b ≤ c ∧ c ≤ 13 ∧ a+b+c+m = 29 then arrangements a b c m else []

def kept (m : Nat) := (cases m).filter Case.possible

theorem included {a b c m e f g h i j : Nat}
    (l : a ≤ b) (r : b ≤ c) (cap : c ≤ 13) (pop : a+b+c+m = 29)
    (lo : m+e+f+g+h+i+j ≤ 3) : (⟨a,b,c,m,e,f,g,h,i,j⟩ : Case) ∈ cases m := by
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [show 29-m-a-b=c by omega,ite_eq_left ⟨l,r,cap,pop⟩]
  refine List.mem_flatMap.mpr ⟨e,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨f,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨g,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨h,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩

set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem counts0 : (cases 0).length = 1176 ∧ (kept 0).length = 338 := by decide +kernel
theorem counts1 : (cases 1).length = 448 ∧ (kept 1).length = 110 := by decide +kernel
theorem counts2 : (cases 2).length = 133 ∧ (kept 2).length = 46 := by decide +kernel
theorem counts3 : (cases 3).length = 21 ∧ (kept 3).length = 11 := by decide +kernel

theorem total :
    (cases 0).length + (cases 1).length + (cases 2).length + (cases 3).length = 1778 ∧
    (kept 0).length + (kept 1).length + (kept 2).length + (kept 3).length = 505 := by
  have := counts0
  have := counts1
  have := counts2
  have := counts3
  omega

end H30.Budget78

namespace H30
open Budget78
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

def record78 (A B C : Leg s) : Case :=
  ⟨(A.home 13).card,(B.home 13).card,(C.home 13).card,(spare 13 A B C).card,
    C.inside (A.home 13) 13,B.inside (A.home 13) 13,
    A.inside (B.home 13) 13,C.inside (B.home 13) 13,
    B.inside (C.home 13) 13,A.inside (C.home 13) 13⟩

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem need78 :
    (record78 A B C).need ≤ win78 C A B + win78 A B C + win78 B C A := by
  have h := P.target78
  unfold Case.need record78
  dsimp only
  have f := P.few
  have test : (spare 13 A B C).card = 0 ∨ (spare 13 A B C).card = 1 ∨
      (spare 13 A B C).card = 2 ∨ (spare 13 A B C).card = 3 := by omega
  rcases test with e|e|e|e <;> rw [e] at h ⊢ <;> simp only at h ⊢ <;> omega

theorem kept78 (l : (A.home 13).card ≤ (B.home 13).card)
    (r : (B.home 13).card ≤ (C.home 13).card) :
    record78 A B C ∈ kept (spare 13 A B C).card := by
  refine List.mem_filter.mpr ⟨?_,?_⟩
  · have z := P.usage
    unfold used innerLow at z
    exact included l r P.rot.rot.cap P.population (by omega)
  · apply decide_eq_true
    refine ⟨P.low_impossible,P.rot.low_impossible,P.rot.rot.low_impossible,?_⟩
    have a := P.rot.rot.win_row78
    have c := P.rot.win_row78
    rw [spare_rot,spare_rot] at a
    rw [spare_rot] at c
    exact P.need78.trans (Nat.add_le_add (Nat.add_le_add a P.win_row78) c)

end Frame78

theorem Word.rows78 (w : Sweep s) (n : s.card = 32) (ub : H32.Retain.Thirty α)
    (high : 78 ≤ w.count (fun g => g=16)) :
    ∃ (T : Trim w) (D E F : Leg T.core), Frame78 13 D E F ∧
      (D.home 13).card ≤ (E.home 13).card ∧ (E.home 13).card ≤ (F.home 13).card ∧
      (spare 13 D E F).card ≤ 3 ∧ record78 D E F ∈ kept (spare 13 D E F).card := by
  obtain ⟨T,p⟩ := w.frame78 n ub high
  obtain ⟨D,E,F,q,l,r⟩ := p.sorted78
  exact ⟨T,D,E,F,q,l,r,q.few,q.kept78 l r⟩

end
end H30
