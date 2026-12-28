module
public import H32.Clock26
@[expose] public section

/-! A pole starts its local arc by entering slot 14 (numbered from zero).
Until it leaves, no surviving pair can contribute a central event. If both
central steps involving the pole are counted, a window cut has already
been spent by departure, even when departure is at the next mark. -/
namespace H30.Word
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} (w : Sweep s) (W : Window w.L)
variable {p q : α} {t a b : Nat}

def pole26 (p : α) (t : Nat) := w.atPole p (fun g => g=w.chosen26 W t) t

theorem pole26_period (n : s.card=29) (p : α) (t : Nat) :
    w.pole26 W p (t+w.L) = w.pole26 W p t := by
  unfold pole26 atPole chosen26
  rw [W.clock_shift w.length]
  by_cases h : ∃ x y, w.step t x y
  · obtain ⟨x,y,e⟩ := h
    rw [w.score_of_step e,w.score_of_step ((w.step_mirror _ _ _).mpr e),w.mirror_rank e]
    apply hit_ext
    rw [or_comm]
    exact and_congr_right fun _ => by omega
  · have hn : ¬∃ x y, w.step (t+w.L) x y :=
      fun ⟨x,y,e⟩ => h ⟨y,x,(w.step_mirror _ _ _).mp e⟩
    rw [w.score_idle h,w.score_idle hn]

def both26 (i : Nat) := i=14 ∨ i=15

theorem both26_total (n : s.card=29) (hp : p ∈ s) (first : ∃ t, w.rank t p=0) (a : Nat) :
    span a (a+w.L) (w.atPole p both26) = 2 := by
  have sym : SymGate s.card both26 := by
    unfold SymGate both26
    intro i pos hi
    omega
  let pot := fun i : Nat => min 2 (i-13)
  have change (i : Nat) (pos : 1 ≤ i) (_ : i < s.card) :
      pot (i-1) + hit (both26 i) = pot i := by
    unfold pot hit both26
    split <;> omega
  have eq := w.pole_weight sym hp first pot change a
  rw [n] at eq
  change 0 + span a (a+w.L) (w.atPole p both26) = 2 at eq
  rwa [Nat.zero_add] at eq

theorem pole26_le (p : α) (t : Nat) :
    w.pole26 W p t ≤ w.atPole p both26 t := by
  apply hit_mono
  rintro ⟨x,y,e,h,g⟩
  refine ⟨x,y,e,h,?_⟩
  unfold chosen26 at g
  unfold both26
  omega

def charge26 (p : α) := span 0 w.L (w.pole26 W p)

theorem charge26_le (n : s.card=29) (hp : p ∈ s) (first : ∃ t, w.rank t p=0) :
    w.charge26 W p ≤ 2 := by
  rw [← w.both26_total n hp first 0,Nat.zero_add]
  exact span.mono (Nat.zero_le _) fun t _ _ => w.pole26_le W p t

theorem charge26_miss (n : s.card=29) (hp : p ∈ s) (first : ∃ t, w.rank t p=0)
    {y : α} (e : w.step t p y) (g : both26 (w.rank t y)) (miss : w.rank t y ≠ w.chosen26 W t) :
    w.charge26 W p ≤ 1 := by
  have lt : t+1 ≤ t+w.L := by have := w.length; omega
  have mono := span.mono lt (fun u _ _ => w.pole26_le W p u)
  have eq := w.both26_total n hp first t
  have h : w.atPole p both26 t=1 := by
    unfold atPole
    rw [w.score_of_step e]
    exact hit_yes ⟨Or.inl rfl,g⟩
  have z : w.pole26 W p t=0 := by
    unfold pole26 atPole
    rw [w.score_of_step e]
    exact hit_no (fun q => miss q.2)
  rw [← span.join (show t ≤ t+1 by omega) lt,span.one,h] at eq
  unfold charge26
  rw [← span.period (w.pole26_period W n p) t,← span.join (show t ≤ t+1 by omega) lt,span.one,z]
  omega

structure Start26 (p : α) (a b u : Nat) : Prop where
  left : a < u
  right : u ≤ b
  price : w.charge26 W p ≤ 2
  paid : w.charge26 W p + W.clock a ≤ 1 + W.clock u
  blocks : ∀ {x y : α} {t : Nat}, a ≤ t → t ≤ u → w.step t x y →
    both26 (w.rank t y) → p=x ∨ p=y

theorem start26 (n : s.card=29) (size : 5 ≤ s.card)
    (A : (w.motion size).Mark p a) (B : (w.motion size).Mark q (b+w.L))
    (pq : p ≠ q) (ab : a ≤ b) (len : b < a+w.L) :
    ∃ u, w.Start26 W p a b u := by
  have hp : p ∈ s := A.1
  have hq : q ∈ s := B.1
  obtain ⟨m,_,_,f⟩ := A.2.2.2
  have first : ∃ t, w.rank t p=0 := ⟨m,f⟩
  have x : w.rank a p+1=s.card/2 := A.2.1
  have y : w.rank (a+1) p=s.card/2 := A.2.2.1
  have z : w.rank (b+w.L+1) q=s.card/2 := B.2.2.1
  have low (t : Nat) (l : a < t) (r : t ≤ a+w.L) : 14 ≤ w.rank t p := by
    have h : s.card/2 ≤ w.rank t p := (w.motion size).after A l r
    omega
  have next := w.rank_mirror hq (b+1)
  rw [show b+1+w.L=b+w.L+1 by omega] at next
  have diff : w.rank (b+1) p ≠ w.rank (b+1) q := fun e => pq (w.rank_inj _ hp hq e)
  have far := low (b+1) (by omega) len
  have strict : a<b := by
    rcases ab.eq_or_lt with rfl|lt
    · omega
    · exact lt
  obtain ⟨u,⟨au,h⟩,least⟩ := firstHit (fun t => a < t ∧ 15 ≤ w.rank (t+1) p)
    ⟨b,by omega,by omega⟩
  have ub : u ≤ b := least b ⟨by omega,by omega⟩
  have flat (t : Nat) (l : a < t) (r : t ≤ u) : w.rank t p=14 := by
    have := low t l (by omega)
    by_contra h
    have eq : t-1+1=t := by omega
    have ht : 15 ≤ w.rank (t-1+1) p := by rw [eq];omega
    have later : a<t-1 := by
      by_contra early
      rw [show t=a+1 by omega] at h
      omega
    have := least (t-1) ⟨later,ht⟩
    omega
  obtain ⟨v,e⟩ := w.rising_step hp a (by omega)
  obtain ⟨d,r⟩ := w.rising_step hp u (by have := flat u au le_rfl; omega)
  have g : w.rank a v=14 := by have := w.exchange e; omega
  have j : w.rank u d=15 := by have := w.exchange r;have := flat u au le_rfl;omega
  have price := w.charge26_le W n hp first
  refine ⟨u,au,ub,price,?_,?_⟩
  · have mon := W.clock_mono au.le
    by_cases eq : W.clock a=W.clock u
    · by_cases ne : w.rank a v ≠ w.chosen26 W a
      · have := w.charge26_miss W n hp first e (.inl g) ne
        omega
      · have ne' : w.rank u d ≠ w.chosen26 W u := by unfold chosen26 at *;omega
        have := w.charge26_miss W n hp first r (.inr j) ne'
        omega
    · omega
  · intro x' y' t l tcut step gate
    rcases l.eq_or_lt with rfl|after
    · exact .inl (w.single e step).1
    · have mid := flat t after tcut
      have := w.exchange step
      rcases gate with lo|hi
      · exact .inr (w.rank_inj t hp (w.domain step.1).2 (by omega))
      · exact .inl (w.rank_inj t hp (w.domain step.1).1 (by omega))

end
end H30.Word
