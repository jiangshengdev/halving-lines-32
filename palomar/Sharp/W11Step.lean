module

public import Sharp.Panel
public import Sharp.WingSupport
public import Sharp.Dense
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Ignore the order of the last h labels. The compressed rank is the
ordinary Lehmer rank divided by h!. An ascent wholly inside the omitted
part preserves this rank. An ascent at the cut strictly increases the
last retained digit. All other ascents have explicit compressed offsets.
-/
namespace H30.Cert.W11
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {i j g k h t n a b u d p q r s y z x : Nat} {v w : List Nat}


def states (h : Nat) := fact 10 / fact h
def block (h t : Nat) := fact (t-1) / fact h
def slab (h t : Nat) := block h t * (t+1)
def cycle (h t : Nat) := slab h t * t
def delta (h t u : Nat) := block h t * (t+(t-1)*u)

inductive Compressed (h t : Nat) : Nat → Nat → Prop where
  | hidden (ht : t < h) (r) : Compressed h t r r
  | border (ht : t = h) (p a b : Nat) (le : a ≤ b) (lt : b < t) :
      Compressed h t ((t+1)*p+a) ((t+1)*p+(b+1))
  | inner (ht : h < t) (p a u d : Nat) (sum : a+u < t) (sd : d < block h t) :
      Compressed h t (cycle h t*p+(slab h t*a+(block h t*u+d)))
        (cycle h t*p+(slab h t*a+(block h t*u+d))+delta h t u)

theorem factor (le : h ≤ t) : fact h * (fact t / fact h) = fact t := by
  apply Nat.mul_div_cancel'
  induction le with
  | refl => exact dvd_refl _
  | step _ ih => rw [fact]; exact Nat.dvd_mul_right_of_dvd ih _

theorem quotient (le : h ≤ t) (r : Nat) :
    r / fact h / (fact t / fact h) = r / fact t := by
  rw [Nat.div_div_eq_div_mul,factor le]

theorem small (le : h ≤ t) (hr : r < fact t) : r / fact h < fact t / fact h := by
  rw [Nat.div_lt_iff_lt_mul (fact_pos _),Nat.mul_comm,factor le]
  exact hr

theorem code (step : Asc v i w) (len : v.length = k) (ht : t = k-i) :
    ∃ p a b d, a ≤ b ∧ b < t ∧ d < fact (t-1) ∧
      rank v = fact t*((t+1)*p+a) + (fact (t-1)*b+d) ∧
      rank w = fact t*((t+1)*p+(b+1)) + (fact (t-1)*a+d) := by
  cases step with
  | @mk l r x y xy =>
    simp only [List.length_append,List.length_cons] at len
    rw [show t = r.length+1 by omega]
    obtain ⟨p,hv,hw⟩ := rank_join l (List.Perm.swap y x r)
    have e : less x (y::r) = less x r := by
      simp [less,Nat.not_lt_of_ge xy.le]
    have f : less y (x::r) = less y r+1 := by simp [less,xy]
    have ord := Wing.less_mono xy.le r
    refine ⟨p,less x r,less y r,rank r,ord,Nat.lt_succ_of_le List.countP_le_length,rank_lt _,?_,?_⟩
    · rw [hv]
      simp only [rank,List.length_cons,e,Nat.add_sub_cancel,fact]
      ring
    · rw [hw]
      simp only [rank,List.length_cons,f,Nat.add_sub_cancel,fact]
      ring

theorem upper_digit (pos : 0 < t) (ha : a < t) (dsmall : d < fact (t-1)) :
    (fact t*p+(fact (t-1)*a+d))/fact t = p := by
  have bound : fact (t-1)*a+d < fact t := by
    have h := Nat.mul_le_mul_left (fact (t-1)) ha
    rw [Nat.mul_succ] at h
    cases t with
    | zero => omega
    | succ t =>
      rw [fact]
      simp only [Nat.add_sub_cancel] at dsmall h ⊢
      omega
  rw [Nat.mul_add_div (fact_pos _),Nat.div_eq_of_lt bound,Nat.add_zero]

theorem lower_code (ht : h < t) (p a d : Nat) :
    (fact t*p + (fact (t-1)*a+d))/fact h =
      block h t * (t*p+a) + d/fact h := by
  have hb : fact h * block h t = fact (t-1) := factor (by omega)
  have ht' : fact (t-1)*t = fact t := by
    cases t with
    | zero => omega
    | succ t => rfl
  rw [← ht',← hb,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,← Nat.add_assoc,
    ← Nat.mul_add,Nat.mul_add_div (fact_pos _),Nat.mul_add]

theorem compressed (h : Nat) (step : Asc v i w) (len : v.length = k) :
    Compressed h (k-i) (rank v/fact h) (rank w/fact h) := by
  let t := k-i
  have pos : 0 < t := Nat.sub_pos_of_lt (len ▸ step.range.2)
  obtain ⟨p,a,b,d,le,bt,sd,hv,hw⟩ := code step len (show t = k-i from rfl)
  rw [hv,hw]
  by_cases hi : h < t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [lower_code hi,lower_code hi]
    have es : d/fact h < block h t := small (by omega) sd
    have m := Compressed.inner hi p a u (d/fact h) bt es
    convert m using 1
    · simp only [cycle,slab]
      ring
    · simp only [cycle,slab,delta]
      rw [show t=t-1+1 by omega]
      simp only [Nat.add_sub_cancel]
      ring
  have l := upper_digit (p:=(t+1)*p+a) pos bt sd
  have r := upper_digit (p:=(t+1)*p+(b+1)) pos (le.trans_lt bt) sd
  by_cases eq : t = h
  · rw [← eq,l,r]
    exact .border rfl p a b le bt
  · rw [← quotient (show t ≤ h by omega), ← quotient (r:=fact t*((t+1)*p+(b+1)) +
      (fact (t-1)*a+d)) (show t ≤ h by omega),l,r]
    have same : ((t+1)*p+a)/(fact h/fact t) =
        ((t+1)*p+(b+1))/(fact h/fact t) := by
      have f : fact h / fact t = (t+1) * (fact h / fact (t+1)) := by
        have e := factor (show t+1 ≤ h by omega)
        rw [fact,Nat.mul_assoc] at e
        exact (Nat.div_eq_of_eq_mul_right (fact_pos _) e.symm)
      rw [f,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (by omega : 0 < t+1),Nat.mul_add_div (by omega : 0 < t+1),
        Nat.div_eq_of_lt (show a < t+1 by omega),Nat.div_eq_of_lt (show b+1 < t+1 by omega)]
    rw [same]
    exact .hidden (by omega) _

end H30.Cert.W11
