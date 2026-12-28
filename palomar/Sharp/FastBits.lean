module

public import Sharp.Packed

@[expose] public section

/-! Repeated bit masks by doubling. Only coverage of genuine sources is needed. -/
namespace H30.Cert
open H28.Finite.Bytes H28.Finite.Rank

def repeatBits (p w : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | f+1,n =>
    if n=0 then 0 else
    let a := repeatBits p w f (n/2)
    let b := a ||| (a <<< (8*(p*(n/2))))
    if n%2=1 then w ||| (b <<< (8*p)) else b

def lit (m r : Nat) : Prop := (get m r).testBit 7 = true

theorem lit_or {a b r} : lit (a ||| b) r ↔ lit a r ∨ lit b r := by
  simp only [lit,H28.Finite.Bytes.get,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_or,Bool.and_eq_true,
    Bool.or_eq_true]
  tauto

theorem lit_shl {a d r} (h : lit a r) : lit (a <<< (8*d)) (d+r) := by
  unfold lit
  rw [get_shl];exact h

theorem repeatBits_lit {p w r f n j : Nat} (inWord : lit w r)
    (hn : n < 2^f) (hj : j < n) : lit (repeatBits p w f n) (p*j+r) := by
  induction f generalizing n j with
  | zero => rw [Nat.pow_zero] at hn;omega
  | succ f ih =>
    rw [Nat.pow_succ] at hn
    have le {j : Nat} (hj : j < n/2) := ih (n:=n/2) (j:=j) (by omega) hj
    let a := repeatBits p w f (n/2)
    let b := a ||| (a <<< (8*(p*(n/2))))
    have block (i : Nat) (hi : i < n/2+n/2) : lit b (p*i+r) := by
      apply lit_or.mpr
      by_cases h : i < n/2
      · exact .inl (le h)
      · have e : i = n/2+(i-n/2) := by omega
        right
        rw [e,Nat.mul_add, Nat.add_assoc]
        exact lit_shl (le (by omega))
    rw [repeatBits,ite_eq_right (by omega)]
    split
    · apply lit_or.mpr
      cases j with
      | zero => left; simpa only [Nat.mul_zero,Nat.zero_add] using inWord
      | succ j =>
        right
        rw [Nat.mul_succ,Nat.add_comm (p*j),Nat.add_assoc]
        exact lit_shl (block j (by omega))
    · exact block j (by omega)

def groups (n t : Nat) := n / period t + if n % period t = 0 then 0 else 1

def stripe (n t u : Nat) : Nat :=
  let b := (fill (base t) 128) <<< (8*(base t*u))
  let v := repeatBits (stride t) b 40 (t-u)
  repeatBits (period t) v 40 (groups n t) &&& fill n 128

theorem stripe_lit {n t r} (small : n < 2^40-1) (tiny : t < 2^40)
    (hr : r < n) (src : openAt t r = true) : lit (stripe n t (gap t r)) r := by
  have s : r % period t / stride t + gap t r < t := of_decide_eq_true src
  have ht : 0 < t := lt_of_le_of_lt (Nat.zero_le _) s
  have hb : 0 < base t := fact_pos _
  have hst : 0 < stride t := Nat.mul_pos hb (by omega)
  have hp : 0 < period t := Nat.mul_pos hst ht
  let u := gap t r
  let j := r / period t
  let i := r % period t / stride t
  let d := r % stride t % base t
  have ji : j < groups n t := by
    have q : r / period t ≤ n / period t := Nat.div_le_div_right hr.le
    unfold groups j
    split
    · rename_i z
      have := Nat.div_add_mod n (period t)
      rw [Nat.add_zero,Nat.div_lt_iff_lt_mul hp,Nat.mul_comm]
      omega
    · omega
  have bound : groups n t < 2^40 := by
    have := Nat.div_le_self n (period t)
    unfold groups;split <;> omega
  have eq : period t*j+(stride t*i+(base t*u+d)) = r := by
    unfold j i d u gap
    rw [Nat.div_add_mod,← Nat.mod_mod_of_dvd r (show stride t ∣ period t from Nat.dvd_mul_right _ _),
      Nat.div_add_mod,Nat.div_add_mod]
  have w : lit (fill (base t) 128) d := by
    unfold lit d
    rw [get_fill (Nat.mod_lt _ hb) (by decide)]
    decide
  have b := lit_shl (d:=base t*u) w
  have v := repeatBits_lit (n:=t-u) (p:=stride t) (f:=40) (j:=i) b (by omega)
      (by unfold i u;omega)
  have o := repeatBits_lit (p:=period t) v bound ji
  rw [eq] at o
  unfold lit stripe
  rw [get_and, Nat.testBit_and,get_fill hr (by decide)]
  exact Bool.and_eq_true_iff.mpr ⟨o,by decide⟩
end H30.Cert
