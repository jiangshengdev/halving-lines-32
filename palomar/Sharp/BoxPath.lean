module

public import Sharp.BoxModel

@[expose] public section

/-! Induction over actual projected walks, including all legal skips, all
authorized small payments, and all moves in a column. -/
namespace H30.Cert
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {k a b e f ban price i j g r p q u v : Nat}
variable {X Y : List Nat} {cs : List Col} {hs : List Hit} {c : Col}


private theorem boxMask_split {h : Hit}
    (no : (ban &&& Align.bandMask (faceScript false (h :: hs))) = 0) :
    (ban &&& Align.bandMask (faceScript false [h])) = 0 ∧
      (ban &&& Align.bandMask (faceScript false hs)) = 0 := by
  rw [← List.singleton_append,faceScript_append,Align.bandMask_append,Nat.and_or_distrib_left] at no
  have aux (j : Nat) := congrArg (fun n : Nat => n.testBit j) no
  simp only [Nat.testBit_or,Nat.zero_testBit,Bool.or_eq_false_iff] at aux
  exact ⟨Nat.eq_of_testBit_eq (fun j => by rw [Nat.zero_testBit];exact (aux j).1),
         Nat.eq_of_testBit_eq (fun j => by rw [Nat.zero_testBit];exact (aux j).2)⟩

private theorem boxMember (legal : c.allows i = true) (lt : i < k)
    (cap : capOnBothSides a b X Y (c.event i :: hs))
    (no : (ban &&& Align.bandMask (faceScript false [c.event i])) = 0)
    (low : c.shift+i=12 → c.second=false ∧ 0 < e) :
    i ∈ boxPositions k a b e X Y ban c := by
  have fit : boxFits a b X Y c i = true := by
    have h := cap _ (List.mem_cons_self)
    simp only [Col.event,Nat.add_sub_cancel] at h
    unfold boxFits
    split
    · rename_i n hn
      exact decide_eq_true (h _ hn)
    · rfl
  simp only [boxPositions,List.mem_filter,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq]
  exact ⟨lt,⟨⟨⟨legal,fit⟩,or_iff_not_imp_left.mpr fun h => low (not_not.mp h)⟩,no⟩⟩

private theorem boxThree : three (c.event i :: hs) =
    three hs + (decide (13 ≤ c.shift+i ∧ c.shift+i ≤ 15)).toNat := by
  simp only [three,List.countP_cons,Hit.three,Col.event]
  have h (x : Bool) : (if x then 1 else 0) = x.toNat := by cases x <;> decide
  exact congrArg (List.countP Hit.three hs + ·) (h (decide (13 ≤ c.shift+i ∧ c.shift+i ≤ 15)))

theorem BoxTables.upper {x y : List Nat} {d : Nat}
    (tables : BoxTables k a b e X Y ban cs p u)
    (lim : k ≤ 10) (few : e ≤ 1)
    (path : Walk cs x y hs) (len : x.length = k) (final : y = (List.range k).reverse)
    (caps : capOnBothSides a b X Y hs)
    (budget : d ≤ e)
    (lowLeft : faceLow false hs ≤ d) (lowRight : faceLow true hs = 0)
    (no : (ban &&& Align.bandMask (faceScript false hs)) = 0) :
    three hs + 32 ≤ unit (takePrice p u d) (rank x) := by
  induction path generalizing p u d with
  | stop x =>
    cases tables with
    | nil bias =>
      rw [final]
      unfold takePrice
      rw [ite_self]
      exact bias
  | @skip cs c x y hs path ih =>
    cases tables with
    | cons all ok next =>
      exact le_trans (ih next len final caps budget lowLeft lowRight no)
        (boxTest_leave ok (len ▸ rank_lt x) d)
  | @take cs c x z y hs i swap legal path ih =>
    obtain ⟨first,tail⟩ := boxMask_split no
    have capTail : capOnBothSides a b X Y hs :=
      fun h hm => caps _ (List.mem_cons_of_mem _ hm)
    have pLow : c.shift+i=12 → c.second=false ∧ 0 < e := by
      intro eq
      cases side : c.second <;> simp [faceLow,Col.event,side,eq] at lowLeft lowRight ⊢
      omega
    have mem := boxMember legal (len ▸ swap.range.2) caps first pLow
    have shorter : z.length = k := swap.perm.length_eq.symm.trans len
    cases tables with
    | cons all ok next =>
      rw [all] at mem
      rw [boxThree]
      by_cases low : c.shift+i = 12
      · have side := (pLow low).1
        simp only [faceLow,List.countP_cons,Col.event,side,low,beq_self_eq_true,
          Bool.true_and,ite_true] at lowLeft
        have tailL : faceLow false hs ≤ 0 := by unfold faceLow;omega
        have tailR : faceLow true hs = 0 := by
          simpa [faceLow,List.countP_cons,Col.event,side] using lowRight
        have cost := ih (.cons all ok next) shorter final capTail (Nat.zero_le _) tailL tailR tail
        have bound := boxTest_low ok lim swap len mem low
        have done : d = 1 := by omega
        rw [done,low]
        change three hs + 0 + 32 ≤ unit _ (rank x)
        exact cost.trans bound
      · have tailL : faceLow false hs ≤ d := by
          simpa [faceLow,List.countP_cons,Col.event,low] using lowLeft
        have tailR : faceLow true hs = 0 := by
          simpa [faceLow,List.countP_cons,Col.event,low] using lowRight
        have cost := ih (.cons all ok next) shorter final capTail budget tailL tailR tail
        have bound := boxTest_other ok lim swap len mem low d
        omega

theorem BoxProof.bound
    (t : BoxProof k a b e X Y ban price)
    (path : Projection k a b none 0 hs)
    (caps : capOnBothSides a b X Y hs)
    (lowLeft : faceLow false hs ≤ e)
    (lowRight : faceLow true hs = 0)
    (no : (ban &&& Align.bandMask (faceScript false hs)) = 0) :
    three hs ≤ price := by
  cases t with
  | intro limit few tables start =>
    have total := tables.upper limit few path (List.length_range) rfl caps
      (le_refl _) lowLeft lowRight no
    omega

end H30.Cert
