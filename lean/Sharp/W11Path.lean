module

public import Sharp.W11Book
public import Sharp.DryData

@[expose] public section

/-! Apply checked books to paths with no order assumptions beyond
ascending exchanges and the schedule of the given projection. -/
namespace H30.Cert.W11
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {i j g k h t n a b u d p q r s y z x : Nat} {v w : List Nat}


variable {P Q : Plane} {c : Col} {cs : List Col} {hs : List Hit}

structure Column (h : Nat) (c : Col) (P Q : Plane) : Prop where
  skip : ∀ {v}, v.length=11 → ∀ seen, value h Q false v ≤ value h P seen v
  take : ∀ {v w i}, Asc v i w → v.length=11 → ∀ seen,
    value h P (seenAfter seen (c.event i)) w + gain seen (c.event i) ≤ value h P seen v

theorem pay {e : Hit} (seen : Bool)
    (le : score h P w + (if e.g=14 then score h P w%2+3 else 0) ≤ score h P v) :
    value h P (seenAfter seen e) w + gain seen e ≤ value h P seen v := by
  by_cases marked : e.g=14
  · rw [ite_eq_left marked] at le
    cases seen <;> simp [seenAfter,gain,value,marked] <;> omega
  · have no : (e.g==14)=false := beq_eq_false_iff_ne.mpr marked
    rw [ite_eq_right marked] at le
    cases seen <;> simp [seenAfter,gain,value,no,marked] <;> omega

theorem Book.active (B : Book h g P Q) (eq : g=14-c.shift) : Column h c P Q := by
  refine ⟨fun len => B.skip len,?_⟩
  intro v w i step len seen
  apply pay seen
  have pos := step.range.1
  have e : (c.event i).g = 14 ↔ g=i := by simp only [Col.event];omega
  simp only [e]
  exact B.move step len

/-- The columns with shift at least 14 do not score. Monotonicity
of the next priced column allows them to reuse that same book. -/
theorem Book.idle (B : Book h g P Q) (silent : 14 ≤ c.shift) : Column h c P P := by
  constructor
  · intro v _ seen
    simp only [value,Bool.toNat_false]
    omega
  · intro v w i step len seen
    apply pay seen
    have pos := step.range.1
    have m := B.move step len
    rw [ite_eq_right (show (c.event i).g ≠ 14 by simp only [Col.event];omega)]
    omega

inductive Series (h : Nat) : List Col → Plane → Prop where
  | nil : Series h [] []
  | cons {c : Col} {cs : List Col} {P Q : Plane} (col : Column h c P Q) (tail : Series h cs Q) : Series h (c::cs) P

theorem Series.upper (st : Series h cs P) (sche : Scheduled cs)
    (path : Walk cs v w hs) (len : v.length=11) (seen : Bool) :
    credit cs seen hs ≤ value h P seen v := by
  induction path generalizing P seen with
  | stop => simp [credit,weight,mid]
  | @skip cs c v w hs next ih =>
    cases st with
    | cons col rest =>
      have tail : Scheduled cs := (List.nodup_cons.mp sche).2
      rw [credit_skip sche seen next]
      exact (ih rest tail len false).trans (col.skip len seen)
  | @take cs c v u w hs i swap leg next ih =>
    have b := ih st sche (swap.perm.length_eq.symm.trans len) (seenAfter seen (c.event i))
    cases st with
    | cons col rest =>
      rw [credit_take,Nat.add_comm]
      exact (Nat.add_le_add_right b _).trans (col.take swap len seen)

theorem Series.bound (st : Series h (columns 11 a b none 0) P)
    (sche : Scheduled (columns 11 a b none 0))
    (limit : value h P false (List.range 11) ≤ n) : Dry.WCap 11 a b n := by
  intro hs path
  rw [← credit_cold (columns 11 a b none 0) hs]
  exact (st.upper sche path List.length_range false).trans limit

end H30.Cert.W11
