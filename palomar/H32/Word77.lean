module
public import FiniteReversal
@[expose] public section

/-! A 32-label reduced reversal using gate 16 exactly 77 times.
This result makes no geometric realizability assertion. -/
namespace H32.Word77
open H30 H30.Literal
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def exampleWord : List Nat := [
  16, 17, 16, 18, 17, 16, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 18,
  19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
  27, 16, 17, 16, 15, 14, 13, 12, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 16, 15,
  16, 17, 16, 18, 17, 19, 18, 20, 19, 21, 20, 22, 21, 23, 22, 24, 23, 25, 24, 16,
  15, 14, 13, 12, 16, 15, 16, 17, 16, 18, 17, 19, 18, 20, 19, 21, 20, 22, 21, 23,
  22, 16, 15, 14, 13, 16, 17, 16, 15, 14, 16, 15, 16, 17, 16, 18, 17, 19, 18, 20,
  19, 21, 20, 16, 17, 18, 19, 16, 15, 16, 17, 18, 16, 17, 16, 31, 30, 29, 28, 27,
  26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7,
  6, 5, 4, 3, 2, 1, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3,
  16, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 16, 15, 14, 13, 14,
  12, 11, 10, 9, 8, 7, 6, 5, 16, 15, 16, 17, 18, 19, 20, 16, 17, 16, 15, 14,
  13, 12, 11, 10, 9, 8, 7, 6, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 16, 15,
  16, 14, 15, 13, 12, 11, 10, 9, 8, 16, 17, 18, 19, 16, 17, 16, 15, 14, 13, 12,
  11, 10, 9, 16, 15, 16, 14, 15, 13, 14, 12, 13, 11, 12, 10, 11, 16, 15, 16, 17,
  18, 16, 17, 16, 15, 14, 13, 12, 16, 15, 14, 13, 16, 15, 14, 16, 17, 16, 15, 16,
  2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
  22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24,
  25, 26, 27, 28, 29, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 16, 15,
  16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 16, 17, 16, 18, 19, 20, 21, 22,
  23, 24, 25, 26, 18, 17, 16, 15, 14, 13, 12, 16, 15, 14, 13, 16, 17, 18, 19, 20,
  21, 22, 23, 24, 25, 16, 15, 16, 17, 16, 18, 17, 19, 18, 20, 19, 21, 20, 22, 21,
  23, 22, 24, 23, 16, 17, 16, 15, 14, 16, 15, 16, 17, 16, 18, 17, 19, 18, 20, 19,
  21, 20, 22, 21, 13, 16, 17, 16, 15, 14, 16, 15, 16, 18, 17, 16, 19, 18, 17, 16,
  15, 16, 20, 19, 18, 17, 16, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18,
  17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]

theorem length : exampleWord.length = 496 := by decide +kernel
theorem middle : exampleWord.count 16 = 77 := by decide +kernel

theorem cons (n g t x : Nat) (q : List Nat) :
    pos n (g::q) (t+1) x = pos n q t (swapAt n g x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [pos,ih,pos]
      simp only [entry,List.getElem?_cons_succ]

theorem fold (n : Nat) (q : List Nat) (x : Nat) :
    pos n q q.length x = q.foldl (fun v g => swapAt n g v) x := by
  induction q generalizing x with
  | nil => rfl
  | cons g q ih => rw [List.length_cons,cons,ih,List.foldl_cons]

theorem checked : (List.range 32).all (fun x => decide
    (exampleWord.foldl (fun v g => swapAt 32 g v) x + x + 1 = 32)) = true := by
  decide +kernel

theorem reversed : Reversal 32 exampleWord := by
  refine ⟨by rw [length]; decide,by rw [length],?_⟩
  intro x hx
  rw [fold]
  exact of_decide_eq_true (List.all_eq_true.mp checked x (List.mem_range.mpr hx))

theorem attained : ∃ w : Sweep (Finset.range 32), w.count (fun g => g=16) = 77 := by
  obtain ⟨w,h⟩ := to_sweep reversed
  exact ⟨w,(h 16).trans middle⟩

end H32.Word77
