module
public import H32.Token26
@[expose] public section

/-! One scalar bound suffices for the exceptional group of size 8.
Charge +1 at a physical gate from 12 through 15 and -1 at gate 11.
The checked potential is nonnegative and does not require a fixed
terminal permutation. -/
namespace H30.Rate26
open H30.Finite H30.Cert H30.Chip H28.Finite.Bytes H28.Finite.Rank

def hot (x : Token) := decide (12 ≤ depth x.c + x.i ∧ depth x.c + x.i ≤ 15)
def low (x : Token) := decide (depth x.c + x.i = 11)

def mark (n p : Nat) (flag : Bool) :=
  if flag then trim n p + fill n 1 else trim n p

def page (k c p q : Nat) : Bool :=
  let n := fact k
  (decide (n < 2^40-1 ∧ k < 2^40) && trim n (mark n p true) == mark n p true) &&
  leAt n (fill n 255) (trim n q) (trim n p) &&
  (List.range k).all fun i =>
    !(0<i) || (List.range (k-i)).all fun u =>
      guards n (jump (k-i) u) (stripe n (k-i) u)
        (mark n p (hot ⟨c,0,i⟩)) (mark n p (low ⟨c,0,i⟩))

def complete (k a b : Nat) (p : Nat → Nat) :=
  (List.range (b-a)).all fun j => page k (a+j) (p (a+j)) (p (a+j+1))

variable {a b c t r k p q : Nat} {v u w : List Nat} {x : Token}
variable {F : Nat → Nat} {xs : List Token}

theorem mark_get {n : Nat} (h : r<n) (p : Nat) (flag : Bool) :
    get (mark n p flag) r = unit p r + flag.toNat := by
  cases flag
  · exact get_trim h p
  · simp only [mark,ite_true,Bool.toNat_true]
    rw [get_sum h (fun i hi => by
      rw [get_trim hi,get_fill hi (by decide)];have := unit_lt p i;omega),
      get_trim h,get_fill h (by decide)]

theorem take (ok : page k x.c p q=true) (e : Asc v x.i u) (len : v.length=k) :
    unit p (rank u) + (hot x).toNat ≤ unit p (rank v) + (low x).toNat := by
  have hi : x.i < k := len ▸ e.range.2
  have hr : rank v < fact k := len ▸ rank_lt v
  have hw : rank u < fact k := by rw [← len,e.perm.length_eq];exact rank_lt u
  obtain ⟨src,hu,_,mv⟩ := move (oldAsc e) len
  have root := Bool.and_eq_true_iff.mp ok
  have info := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp root.1).1
  have clean := eq_of_beq info.2
  have sizes := of_decide_eq_true info.1
  have row := List.all_eq_true.mp root.2 x.i (List.mem_range.mpr hi)
  simp only [e.range.1,decide_true,Bool.not_true,Bool.false_or] at row
  have pair := List.all_eq_true.mp row (gap (k-x.i) (rank v)) (List.mem_range.mpr hu)
  have small (flag : Bool) (j) (hj : j < fact k) :
      get (mark (fact k) p flag) j < 128 := by
    cases flag
    · exact trim_small hj _
    · rw [← clean];exact trim_small hj _
  have z := guards_sound pair
    (mv ▸ hw : rank v + jump (k-x.i) (gap (k-x.i) (rank v)) < fact k)
    (stripe_lit sizes.1 (by omega) hr src) (small _) (small _)
  rw [← mv,mark_get hw,mark_get hr] at z
  exact z

theorem fetch (ok : complete k a b F=true) (l : a≤c) (h : c<b) :
    page k c (F c) (F (c+1))=true := by
  have y := List.all_eq_true.mp ok (c-a) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le l] at y

theorem across (ok : complete k a b F=true) (l : a≤c) (mid : c≤t) (h : t≤b)
    (hr : r < fact k) : unit (F t) r ≤ unit (F c) r := by
  induction mid with
  | refl => exact le_rfl
  | @step t ct ih =>
    have z := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (fetch (c:=t) ok (l.trans ct) (by omega))).1).2
    have y := leAt_sound z hr (get_fill hr (by decide)) (fun _ hi => trim_small hi _)
    rw [get_trim hr,get_trim hr] at y
    exact y.trans (ih (by omega))

theorem follow (ok : complete k a b F=true) (l : a≤c)
    (path : Path v xs w) (len : v.length=k) (ord : xs.Pairwise Token.order)
    (fit : ∀ x ∈ xs, c≤x.c ∧ x.c<b) :
    xs.countP hot ≤ unit (F c) (rank v) + xs.countP low := by
  induction path generalizing c with
  | done => simp
  | @step v u w x xs asc _ ih =>
    obtain ⟨le,hi⟩ := fit x List.mem_cons_self
    have prior := across ok l le hi.le (show rank v < fact k from len ▸ rank_lt _)
    have step := take (x:=x) (fetch ok (l.trans le) hi) asc len
    obtain ⟨prev,sorted⟩ := List.pairwise_cons.mp ord
    have tail := ih (l.trans le) (asc.perm.length_eq.symm.trans len) sorted fun y m =>
      ⟨(prev y m).1,(fit y (List.mem_cons_of_mem _ m)).2⟩
    simp only [List.countP_cons]
    cases ha : hot x <;> cases hb : low x <;> simp [ha,hb] at step ⊢ <;> omega

def Bound (k a b n : Nat) : Prop :=
  ∀ {B : Board} {xs : List Token}, B.k=k → B.a=a → B.stop=b → Record B xs →
    xs.countP hot ≤ n + xs.countP low

theorem sound {n : Nat} (ok : complete k a b F=true)
    (start : unit (F a) (rank (List.range k)) ≤ n) : Bound k a b n := by
  intro B xs ek ea eb script
  subst k a b
  exact (follow ok le_rfl script.path List.length_range script.order fun _ m =>
    ⟨(script.fit _ m).1,(script.fit _ m).2.1⟩).trans (Nat.add_le_add_right start _)

end H30.Rate26
