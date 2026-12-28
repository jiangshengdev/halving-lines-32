module

public import Sharp.DryScene

@[expose] public section

/-! A second central use in the same column needs a neighboring local
gate first. Thus each unit in the score can be charged to a distinct
band event. -/
namespace H30.Finite

def Falling (v : List Nat) (i : Nat) : Prop :=
  ∃ x y, v[i-1]? = some x ∧ v[i]? = some y ∧ y < x

namespace Asc
variable {v u : List Nat} {i j : Nat}

theorem falls (step : Asc v i u) : Falling u i := by
  cases step with
  | @mk l r x y xy =>
    refine ⟨y,x,?_,?_,xy⟩ <;>
      rw [List.getElem?_append_right (by omega)] <;> simp

theorem not_falling (step : Asc v i u) (bad : Falling v i) : False := by
  cases step with
  | @mk l r x y xy =>
    obtain ⟨a,b,c,d,e⟩ := bad
    rw [List.getElem?_append_right (by omega)] at c d
    simp at c d
    omega

theorem away (step : Asc v i u) (off : j+1 < i ∨ i < j) : v[j]? = u[j]? := by
  cases step with
  | @mk l r x y xy =>
    rcases off with h|h
    · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      obtain ⟨n,a⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j-l.length by omega)
      rw [a,Nat.add_comm]
      rfl

theorem keeps (step : Asc v i u) (off : i+1 < j ∨ j+1 < i) (d : Falling v j) :
    Falling u j := by
  obtain ⟨x,y,a,b,c⟩ := d
  exact ⟨x,y,(step.away (by omega)).symm.trans a,(step.away (by omega)).symm.trans b,c⟩

end Asc

def StableAt (cs : List Col) (seen : Bool) (v : List Nat) : Prop :=
  match cs with
  | [] => True
  | c::_ => seen = true → c.shift < 14 ∧ Falling v (14-c.shift)

theorem cold_stable (cs : List Col) (v : List Nat) : StableAt cs false v := by
  cases cs <;> simp [StableAt]

theorem credit_extra (c : Col) (cs : List Col) (s : Bool) (hs : List Hit) :
    credit (c::cs) s hs ≤ weight hs+1 := by simp only [credit];split <;> omega

theorem Walk.credit_le_three {cs v w hs} (p : Walk cs v w hs) (sch : Scheduled cs)
    {seen : Bool} (st : StableAt cs seen v) : credit cs seen hs ≤ three hs := by
  induction p generalizing seen with
  | stop => simp [credit,weight,mid,three]
  | @skip cs c v w hs next ih =>
    rw [credit_skip sch seen next]
    exact ih (List.nodup_cons.mp sch).2 (cold_stable _ _)
  | @take cs c v u w hs i sw ok next ih =>
    rw [credit_take]
    have e : three (c.event i :: hs) =
        three hs + if 13 ≤ c.shift+i ∧ c.shift+i ≤ 15 then 1 else 0 := by
      simp only [three,List.countP_cons,Col.event,Hit.three,decide_eq_true_eq]
    rw [e]
    have pos := sw.range.1
    by_cases center : c.shift+i=14
    · have sh : 14-c.shift = i := by omega
      have cold : seen = false := by
        refine Bool.eq_false_iff.mpr fun act => ?_
        have d := (st act).2
        rw [sh] at d
        exact sw.not_falling d
      have hot : StableAt (c::cs) true u := by
        exact fun _ => ⟨by omega,by rw [sh];exact sw.falls⟩
      have bound := ih sch hot
      simp only [gain,seenAfter,Col.event,center,cold,beq_self_eq_true,ite_true,Bool.or_true,
        Bool.false_eq_true,ite_false]
      rw [ite_eq_left (by decide)]
      omega
    · have gain0 : gain seen (c.event i) = 0 := by simp [gain,Col.event,center]
      have same : seenAfter seen (c.event i) = seen := by simp [seenAfter,Col.event,center]
      rw [gain0,same,Nat.zero_add]
      split
      next =>
        have cap := ih sch (cold_stable _ _)
        rw [credit_cold] at cap
        exact (credit_extra c cs seen hs).trans (Nat.add_le_add_right cap _)
      next off =>
        rw [Nat.add_zero]
        apply ih sch
        intro h
        obtain ⟨lo,d⟩ := st h
        exact ⟨lo,sw.keeps (by omega) d⟩

theorem Walk.weight_le_three {cs v w hs} (p : Walk cs v w hs) (sch : Scheduled cs) :
    weight hs ≤ three hs := by
  rw [←credit_cold cs]
  exact p.credit_le_three sch (cold_stable _ _)

theorem scheduled_columns (k a b : Nat) : Scheduled (columns k a b none 0) := by
  unfold Scheduled List.Nodup
  apply List.pairwise_map.mpr
  refine (Transfer.columns_strict k a b).imp ?_
  intro x y lt eq
  have e : x.second = y.second ∧ x.shift = y.shift := Prod.mk.inj eq
  simp only [Transfer.columnKey,e.1,e.2,lt_self_iff_false] at lt

theorem Projection.weight_le_three {k a b hs} (p : Projection k a b none 0 hs) :
    weight hs ≤ three hs := Walk.weight_le_three p (scheduled_columns _ _ _)

end H30.Finite
