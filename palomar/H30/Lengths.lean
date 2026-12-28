module

-- Adapted from jiangshengdev/halving-lines-28 (4fa7f19), H28/Lengths.lean by src/derive.py
public import Std

@[expose] public section

namespace H30.Lengths

def pairs (n : Nat) := n * (n-1) / 2

@[simp] theorem pairs_zero : pairs 0 = 0 := rfl

theorem pairs_succ (n : Nat) : pairs (n+1) = pairs n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (n.succ.succ * n.succ) / 2 = n.succ * n / 2 + n.succ
    rw [Nat.succ_mul, Nat.mul_succ, Nat.add_assoc, ← Nat.two_mul,
      Nat.add_mul_div_left _ _ (by decide)]

theorem twice (n : Nat) : 2 * pairs n = n*n - n := by
  have h : 2 * pairs n + n = n*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pairs_succ, Nat.mul_add, Nat.succ_mul n n.succ, Nat.mul_succ n n]
      omega
  omega

def cap (k a b : Nat) := pairs k - pairs (k - (15-b)) - pairs (k - (15-a))

set_option maxHeartbeats 0 in
private theorem balanced_fin :
    ∀ i j : Fin 13, let a := i.val; let b := j.val; let c := 27-a-b
    c ≤ 12 → 90 ≤ cap b a c + cap c b a + cap a c b → a=9 ∧ b=9 ∧ c=9 := by
  decide +kernel

theorem balanced {a b c : Nat} (ha : a ≤ 12) (hb : b ≤ 12) (hc : c ≤ 12)
    (sum : a+b+c = 27) (hits : 90 ≤ cap b a c + cap c b a + cap a c b) :
    a=9 ∧ b=9 ∧ c=9 := by
  have h := balanced_fin ⟨a,by omega⟩ ⟨b,by omega⟩
  change 27-a-b ≤ 12 → 90 ≤ cap b a (27-a-b) + cap (27-a-b) b a + cap a (27-a-b) b →
    a=9 ∧ b=9 ∧ 27-a-b=9 at h
  rw [show 27-a-b=c by omega] at h
  exact h hc hits

end H30.Lengths
