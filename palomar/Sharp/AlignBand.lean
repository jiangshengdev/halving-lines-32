module

public import Sharp.AlignModel

@[expose] public section

/-! Band-cell occupancy on a small group. For k ≤ 8, the local index
is at most 7. The masks retain presence at each of the three gates. -/
namespace H30.Align

def bandBit (g i : Nat) : Nat := 1 <<< (8*(g-13)+i)

def bandMask : List (Nat × Nat) → Nat
  | [] => 0
  | (g,i)::xs => bandBit g i ||| bandMask xs

def AcceptsBand (a k b m ticket : Nat) (x y : List Nat) (u v score : Nat) : Prop :=
  ∃ lu lv, AcceptsWords a k b m ticket x y lu lv score ∧
    (u &&& bandMask lu) = u ∧ (v &&& bandMask lv) = v

theorem AcceptsWords.band {a k b m ticket score : Nat} {x y : List Nat}
    {u v : List (Nat × Nat)} (run : AcceptsWords a k b m ticket x y u v score) :
    AcceptsBand a k b m ticket x y (bandMask u) (bandMask v) score :=
  ⟨u,v,run,Nat.and_self _,Nat.and_self _⟩

theorem AcceptsWords.single {a k b m ticket score : Nat} {x y : List Nat}
    {u v : List (Nat × Nat)} (run : AcceptsWords a k b m ticket x y u v score) :
    AcceptsBand a k b m ticket x y (bandMask u) 0 score :=
  ⟨u,v,run,Nat.and_self _,Nat.zero_and _⟩

theorem bandMask_append (l r : List (Nat × Nat)) :
    bandMask (l++r) = bandMask l ||| bandMask r := by
  induction l with
  | nil => simp [bandMask]
  | cons h l ih => simp only [List.cons_append,bandMask,ih,Nat.or_assoc]

theorem bandMask_reverse (l : List (Nat × Nat)) : bandMask l.reverse = bandMask l := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    rw [List.reverse_cons,bandMask_append,ih,Nat.or_comm]
    simp [bandMask]

end H30.Align
