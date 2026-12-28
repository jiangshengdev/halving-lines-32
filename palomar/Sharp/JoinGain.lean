module

public import Sharp.JoinTests

@[expose] public section

/-!
Separate the cost of an aligned arc into a bound for the small group
depending on the endpoint vector y, and the ordinary charge of y.
The unprescribed second face is accounted for only by its charge.
-/
namespace H30.Join
open H30.Finite
variable {r : Small} {z : Entry} {x y : List Nat} {a k e m t f score gain : Nat}
variable {hs : List Hit} {lv : List (Nat × Nat)} {flipped : Bool}

theorem locate (ok : lookupOK flipped m k a e gain = true)
    (xm : x ∈ Budget.vectors k m) (lo : fromGain k a gain x ≤ f)
    (hi : f ≤ available flipped k a e x) :
    ∃ r ∈ smallTable, r.k = k ∧ r.a = a ∧ r.e = e ∧ r.x = x ∧ r.cutoff ≤ f ∧ f ≤ r.limit := by
  have p := List.all_eq_true.mp ok x xm
  dsimp only at p
  have q := (Bool.or_eq_true _ _).mp p
  have good := q.resolve_left (fun no => (Nat.not_lt_of_ge (lo.trans hi)) (of_decide_eq_true no))
  obtain ⟨w,hw,c⟩ := List.any_eq_true.mp good
  simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨ek,ea⟩,ee⟩,ex⟩,a₁⟩,a₂⟩ := c
  exact ⟨w,hw,ek,ea,ee,ex,a₁.trans lo,hi.trans a₂⟩

theorem entry_gain (checks : smallTable.all verifyAdjustments = true) (arcsOK : selectedOK)
    (mr : r ∈ smallTable) (mz : z ∈ r.entries)
    (mt : t < r.x.length) (my : y ∈ Budget.vectors 12 r.x.length)
    (run : Align.AcceptsBand r.a r.k 12 r.x.length t r.x y z.u 0 score)
    (initial : score + r.x.length * (15-r.a) ≤ base r.a r.x.length t +
      Budget.charge r.x (15-r.a) + Budget.charge y (15-r.a))
    (upper : f ≤ z.val) :
    f + score + Budget.charge (Budget.bar r.k r.x) 3 + r.x.length * (15-r.a) ≤
      target r.k r.e r.x.length y + base r.a r.x.length t + Budget.charge y (15-r.a) := by
  by_cases easy : r.estimate z ≤ target r.k r.e r.x.length y
  · unfold Small.estimate at easy
    omega
  have req : r.required z = true := by
    unfold Small.required
    exact decide_eq_true (lt_of_le_of_lt (floor_le _ _ _ y) (lt_of_not_ge easy))
  have prices := List.all_eq_true.mp (List.all_eq_true.mp checks r mr) z mz
  rw [req,Bool.not_true,Bool.false_or] at prices
  have bound : score < (r.arc z t).atEnd y :=
    arcsOK _ (selected_member mr mz req mt) y my score run
  have tested := List.all_eq_true.mp
    (List.all_eq_true.mp prices t (List.mem_range.mpr mt)) y my
  simp only [adjusted,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at tested
  omega

theorem small_gain (checks : smallTable.all verifyAdjustments = true)
    (small : smallOK) (arcsOK : selectedOK)
    (ok : lookupOK flipped m k a e gain = true)
    (len : x.length = m) (xm : x ∈ Budget.vectors k m)
    (ym : y ∈ Budget.vectors 12 m) (ticket : t < m)
    (path : Projection k a 12 none 0 hs)
    (pos : capOnBothSides a 12 x (Budget.bar k x) hs)
    (left : faceLow false hs = e) (right : faceLow true hs = 0)
    (lo : fromGain k a gain x ≤ three hs)
    (hi : three hs ≤ available flipped k a e x)
    (run : Align.AcceptsWords a k 12 m t x y (faceScript false hs) lv score)
    (initial : score + m*(15-a) ≤ base a m t +
      Budget.charge x (15-a) + Budget.charge y (15-a)) :
    three hs + score + Budget.charge (Budget.bar k x) 3 + m*(15-a) ≤
      target k e m y + base a m t + Budget.charge y (15-a) := by
  obtain ⟨w,mw,ek,ea,ee,ex,lower,upper⟩ := locate ok xm lo hi
  subst ek ea ee ex len
  obtain ⟨b,mb,sub,lim⟩ := small w mw path pos left right lower upper
  exact entry_gain checks arcsOK mw mb ticket ym ⟨_,_,run,sub,Nat.zero_and _⟩ initial lim

end H30.Join
