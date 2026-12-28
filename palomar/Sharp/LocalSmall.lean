module

public import Sharp.JoinData

@[expose] public section

/-!
A certificate of a disjunction of mandatory cells. Truth-table lanes
fix the selected bits of the actual first-face mask. Positive bits
containing a listed mask of sufficient price cover the lane. Alternatively, a
checked upper bound obtained by banning a subset of the negative bits
can certify that the requested score is impossible. Neither minimality
nor completeness of any proposed family of bans is assumed.
-/
namespace H30.Join.LocalSmall
open H30.Finite

structure Ticket where
  k : Nat
  a : Nat
  e : Nat
  X : List Nat
  Y : List Nat
  ban : Nat
  price : Nat

def Ticket.Proven (t : Ticket) : Prop :=
  ∀ {hs : List Hit}, Projection t.k t.a 12 none 0 hs →
    capOnBothSides t.a 12 t.X t.Y hs →
    faceLow false hs ≤ t.e → faceLow true hs = 0 →
    (t.ban &&& Align.bandMask (faceScript false hs)) = 0 → three hs ≤ t.price

def Ticket.fits (r : Small) (t : Ticket) : Bool :=
  t.k == r.k && t.a == r.a && decide (r.e ≤ t.e) &&
    Budget.within r.x t.X && Budget.within (Budget.bar r.k r.x) t.Y

def tickets (ts : List Ticket) : Prop := ∀ t ∈ ts, t.Proven

def covered (r : Small) (score m : Nat) : Prop :=
  ∃ z ∈ r.entries, z.u &&& m = z.u ∧ score ≤ z.val

/-- Truth table on the proposed bit order. The least significant lane
is the all-zero assignment. A proposed order may have duplicates or omit
irrelevant bits. Only masks supported on that order are used. -/
def width (bs : List Nat) := 2 ^ bs.length

def index (m : Nat) : List Nat → Nat
  | [] => 0
  | i::bs => if m.testBit i then index m bs + width bs else index m bs

def bitsMask : List Nat → Nat
  | [] => 0
  | i::bs => 2^i ||| bitsMask bs

def stripe (want : Bool) (u : Nat) : List Nat → Nat
  | [] => 1
  | i::bs =>
    let a := stripe want u bs
    let b := a <<< width bs
    if u.testBit i then (if want then b else a) else a ||| b

def table (want : Bool) (u : Nat) (bs : List Nat) : Nat :=
  if u &&& bitsMask bs == u then stripe want u bs else 0

def collect {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | t::ts => f t ||| collect f ts

def layer (r : Small) (ts : List Ticket) (s : Nat) (bits : List Nat) : Bool :=
  let win := collect (fun z : Entry => if s ≤ z.val then table true z.u bits else 0) r.entries
  let loss := collect (fun t : Ticket => if t.price < s then table false t.ban bits else 0) ts
  win ||| loss == 2^(width bits)-1

def tryRow (ts : List Ticket) (r : Small) (bits : List Nat) : Bool :=
  let us := ts.filter (Ticket.fits r)
  (List.range (r.limit + 1)).all fun s => decide (s < r.cutoff) || layer r us s bits

def batch (ts : List Ticket) : List Small → List (List Nat) → Bool
  | [], _ => true
  | _::_, [] => false
  | r::rs, bits::bs => tryRow ts r bits && batch ts rs bs

variable {r : Small} {ts : List Ticket} {s m u i : Nat} {bits : List Nat} {w : Bool}

theorem width_cons (i : Nat) (bs : List Nat) : width (i::bs) = width bs + width bs := by
  rw [width,List.length_cons,pow_succ,width,Nat.mul_two]

theorem index_lt (m : Nat) (bs : List Nat) : index m bs < width bs := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons i bs h =>
    rw [index,width_cons]
    split <;> omega

theorem stripe_hi (w : Bool) (u : Nat) (bs : List Nat) (j : Nat) (h : width bs ≤ j) :
    (stripe w u bs).testBit j = false := by
  induction bs generalizing j with
  | nil =>
    have l : 1 ≤ j := h
    exact Nat.testBit_lt_two_pow (by
      change 1 < 2^j
      exact Nat.one_lt_two_pow (by omega))
  | cons i bs ih =>
    rw [width_cons] at h
    have a := ih j (by omega)
    have b := ih (j - width bs) (by omega)
    rw [stripe]
    split
    · split <;> simp [Nat.testBit_shiftLeft,a,b]
    · simp [Nat.testBit_shiftLeft,a,b]

theorem stripe_sound (h : (stripe w u bits).testBit (index m bits) = true) :
    ∀ j ∈ bits, u.testBit j = true → m.testBit j = w := by
  induction bits with
  | nil => simp
  | cons i bs ih =>
    have l := index_lt m bs
    have a : (stripe w u bs <<< width bs).testBit (index m bs) = false := by
      rw [Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and]
    have b : (stripe w u bs).testBit (index m bs + width bs) = false :=
      stripe_hi _ _ _ _ (by omega)
    have c : (stripe w u bs <<< width bs).testBit (index m bs + width bs) =
        (stripe w u bs).testBit (index m bs) := by
      rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]
    have pair : (u.testBit i = true → m.testBit i = w) ∧
        (stripe w u bs).testBit (index m bs) = true := by
      cases f : u.testBit i <;> cases g : m.testBit i <;> cases w <;>
        simp only [stripe,index,f,g,ite_true,Bool.false_eq_true,ite_false,
          Nat.testBit_or,a,b,c,Bool.false_or,Bool.or_false] at h ⊢ <;> simp_all
    intro j hj hj'
    rcases List.mem_cons.mp hj with rfl|hz
    · exact pair.1 hj'
    · exact ih pair.2 j hz hj'

theorem source (h : (bitsMask bits).testBit i = true) : i ∈ bits := by
  induction bits with
  | nil => simp [bitsMask] at h
  | cons j bs ih =>
    simp only [bitsMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with rfl|l
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih l)

theorem table_sound (h : (table w u bits).testBit (index m bits) = true) :
    u &&& m = if w then u else 0 := by
  unfold table at h
  split at h
  next sub =>
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases bit : u.testBit j = true
    · have q : (u &&& bitsMask bits).testBit j = true := by rw [eq_of_beq sub,bit]
      rw [Nat.testBit_and] at q
      have a := stripe_sound h j (source (Bool.and_eq_true_iff.mp q).2) bit
      cases w <;> simp [a,bit]
    · cases w <;> simp [bit]
  next => simp at h

theorem collect_sound {α : Type} {f : α → Nat} {xs : List α}
    (h : (collect f xs).testBit i = true) : ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp [collect] at h
  | cons t ts ih =>
    rw [collect,Nat.testBit_or] at h
    rcases Bool.or_eq_true_iff.mp h with a|b
    · exact ⟨t,List.mem_cons_self,a⟩
    · obtain ⟨z,hz,u⟩ := ih b
      exact ⟨z,List.mem_cons_of_mem _ hz,u⟩

theorem layer_sound (ok : layer r ts s bits = true)
    (prices : ∀ t ∈ ts, t.ban &&& m = 0 → s ≤ t.price) : covered r s m := by
  unfold layer at ok
  have eq := congrArg (fun x : Nat => x.testBit (index m bits)) (eq_of_beq ok)
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true (index_lt m bits),Nat.testBit_or] at eq
  rcases Bool.or_eq_true_iff.mp eq with a|b
  · obtain ⟨z,hz,h⟩ := collect_sound a
    split at h
    next le => exact ⟨z,hz,table_sound h,le⟩
    next => simp at h
  · obtain ⟨t,ht,h⟩ := collect_sound b
    split at h
    next lt => exact (Nat.not_le_of_gt lt (prices t ht (table_sound h))).elim
    next => simp at h

theorem sound (ok : tryRow ts r bits = true) (h : tickets ts) : r.Sound := by
  intro hs path caps low zero start stop
  have hit := List.all_eq_true.mp ok (three hs) (List.mem_range.mpr (Nat.lt_succ_of_le stop))
  have go := (Bool.or_eq_true_iff.mp hit).resolve_left
    (fun a => Nat.not_lt.mpr start (of_decide_eq_true a))
  apply layer_sound go
  intro t hm banned
  obtain ⟨m,fits⟩ := List.mem_filter.mp hm
  simp only [Ticket.fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fits
  obtain ⟨⟨⟨⟨k,a⟩,e⟩,x⟩,y⟩ := fits
  exact h t m (by rw [k,a];exact path)
    (by rw [a];exact caps.mono x y) (low.le.trans e) zero banned

theorem batch_sound {rs bs} (ok : batch ts rs bs = true) (h : tickets ts) :
    ∀ r ∈ rs, r.Sound := by
  induction rs generalizing bs with
  | nil => simp
  | cons r rs ih =>
    cases bs with
    | nil => contradiction
    | cons bits bs =>
      rw [batch] at ok
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      intro q m
      rcases List.mem_cons.mp m with rfl|u
      · exact sound head h
      · exact ih tail q u

theorem issue {t : Ticket} (a : t.Proven) (b : tickets ts) : tickets (t::ts) := by
  intro u m
  rcases List.mem_cons.mp m with rfl|p
  · exact a
  · exact b u p

theorem nil : tickets [] := by simp [tickets]

theorem append {us} (a : tickets ts) (b : tickets us) : tickets (ts++us) := by
  intro t m
  rcases List.mem_append.mp m with p|p
  · exact a t p
  · exact b t p

end H30.Join.LocalSmall
