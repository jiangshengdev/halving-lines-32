module

public import Sharp.BudgetCap

@[expose] public section

/-! Finite enumeration of sizes, free vectors, and low-gate allocations.
Only the three closed test instances depend on the chosen thresholds. -/
namespace H30.Budget

def vectors (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => (List.range (k+1)).map (fun i => [i])
  | _ => (List.range (k+1)).flatMap (fun j => (List.range (j+1)).map (fun i => [i,j]))

theorem vectors_cover {k m : Nat} {x : List Nat} (small : m ≤ 2) (len : x.length = m)
    (upper : ∀ j ∈ x, j ≤ k) (mono : x.Pairwise (· ≤ ·)) :
    x ∈ vectors k m := by
  subst m
  match x with
  | [] => exact List.mem_singleton_self _
  | [i] =>
    have hi := upper i (by simp)
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  | [i,j] =>
    have hj := upper j (by simp)
    have h : i ≤ j := by simpa using mono
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩⟩
  | _::_::_::_ => simp at small

def groupTest (k a b m e f : Nat) : Bool :=
  (vectors k m).all (fun x => decide (pay k a b e f x ≤ estimate k a m e f))

theorem groupTest_le {k a b m e f : Nat} {x : List Nat}
    (ok : groupTest k a b m e f = true) (mem : x ∈ vectors k m) :
    pay k a b e f x ≤ estimate k a m e f :=
  of_decide_eq_true (List.all_eq_true.mp ok x mem)

def need (m : Nat) := if m = 0 then 88 else if m = 1 then 104 else 118

def snapshot (m a b c ae af be bf ce cf : Nat) : Active :=
  ⟨m,a,b,c,ae,af,be,bf,ce,cf,
    estimate a c m ae af, estimate b a m be bf, estimate c b m ce cf⟩

def keep (q : Active) : Bool :=
  if q.m = 0 then decide ((q.a,q.b,q.c) ∈ noFree) else decide (q ∈ active)

def examine (m a b c ae af be bf ce cf : Nat) : Bool :=
  let q := snapshot m a b c ae af be bf ce cf
  groupTest a c b m ae af &&
  groupTest b a c m be bf &&
  groupTest c b a m ce cf &&
  (if need m ≤ q.ga + q.gb + q.gc then keep q else true)

def forLE (n : Nat) (g : Nat → Bool) := (List.range (n+1)).all g

theorem forLE_true {n i : Nat} {g : Nat → Bool} (h : forLE n g = true) (hi : i ≤ n) :
    g i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr (by omega))

def exam (m : Nat) : Bool :=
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
    examine m a b c ae af be bf ce cf
  else true

theorem exhaust {m a b c ae af be bf ce cf : Nat} (ok : exam m = true)
    (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ 12) (n : a+b+c+m = 27)
    (u : m+ae+af+be+bf+ce+cf ≤ 2) :
    examine m a b c ae af be bf ce cf = true := by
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
