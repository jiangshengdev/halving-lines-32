module

public import Sharp.Guard

@[expose] public section

/-! A Bellman inequality checked simultaneously on complete Lehmer digit classes.
    Price data can be arbitrary. Only the inequalities are used below. -/
namespace H30.Cert
open H28.Finite.Bytes H28.Finite.Rank H30.Finite

def allowed (ban : Bool) (h : Hit) : Bool :=
  !ban || !decide (h.g=13 ∧ h.i=2 ∨ h.g=14 ∧ (h.i=2 ∨ h.i=4) ∨ h.g=15 ∧ h.i=2)

def good (ban : Bool) (hs : List Hit) := ∀ h ∈ hs, allowed ban h = true

def marked (n p : Nat) (h : Hit) := if h.g = 14 then up n p else trim n p

def edge (n t u m p : Nat) : Bool :=
  guards n (jump t u) (stripe n t u) m (trim n p)

def dense (k : Nat) (c : Col) (p q : Price) (ban : Bool := false) : Bool :=
  let n := fact k
  (decide (n < 2^40-1 ∧ k < 2^40) && trim n (up n p) == up n p) &&
  leAt n (fill n 255) (trim n (down n q)) (trim n p) &&
  (List.range k).all fun i =>
    !c.allows i || !allowed ban (c.event i) || (List.range (k-i)).all fun u =>
      edge n (k-i) u (marked n p (c.event i)) p

theorem unit_small {v r} (h : get v r < 128) : unit v r = get v r :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (n:=7) h

theorem dense_leave {k c p q ban} (ok : dense k c p q ban = true) {r : Nat}
    (hr : r < fact k) (seen : Bool) :
    Price.get q false r ≤ Price.get p seen r := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have g := leAt_sound h hr (get_fill hr (by decide)) (fun i hi => trim_small hi _)
  rw [get_trim hr,get_trim hr,unit_small (by
    rw [get_down hr]; have := unit_lt q r;omega),get_down hr] at g
  unfold Price.get
  simp only [Bool.toNat_false]
  omega

theorem dense_take {k c p q ban} (ok : dense k c p q ban = true)
    {v w i} (h : Asc v i w) (hk : v.length = k)
    (legal : c.allows i = true) (act : allowed ban (c.event i) = true) (seen : Bool) :
    Price.get p (seenAfter seen (c.event i)) (rank w) + gain seen (c.event i) ≤
      Price.get p seen (rank v) := by
  have hi : i < k := hk ▸ h.range.2
  have hr : rank v < fact k := hk ▸ rank_lt v
  have hw : rank w < fact k := by rw [← hk,h.perm.length_eq];exact rank_lt w
  obtain ⟨src,hu,_,mv⟩ := move (oldAsc h) hk
  have root := Bool.and_eq_true_iff.mp ok
  have info := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp root.1).1
  have clean := eq_of_beq info.2
  have sizes := of_decide_eq_true info.1
  have a := List.all_eq_true.mp root.2 i (List.mem_range.mpr hi)
  rw [legal,act,Bool.not_true,Bool.false_or,Bool.false_or] at a
  have pair := List.all_eq_true.mp a (gap (k-i) (rank v)) (List.mem_range.mpr hu)
  unfold edge at pair
  have sm (j) (hj : j < fact k) : get (up (fact k) p) j < 128 := by
    rw [← clean];exact trim_small hj _
  have e := guards_sound pair (mv ▸ hw : rank v + jump (k-i) (gap (k-i) (rank v)) < fact k)
    (stripe_lit sizes.1 (by omega) hr src) (fun j hj => by
      unfold marked;split
      · exact sm j hj
      · exact trim_small hj _) (fun i hi => trim_small hi _)
  rw [← mv,get_trim hr] at e
  by_cases score : (c.event i).g = 14
  · rw [marked,ite_eq_left score,get_up hw] at e
    cases seen <;> simp [Price.get,seenAfter,gain,score] <;> omega
  · rw [marked,ite_eq_right score,get_trim hw] at e
    have no : ((c.event i).g == 14) = false := beq_eq_false_iff_ne.mpr score
    cases seen <;> simp [Price.get,seenAfter,gain,score,no] <;> omega

/-- An inductive chain of checked column certificates. -/
inductive Tables (k : Nat) (ban : Bool) : List Col → Price → Prop
  | nil : Tables k ban [] 0
  | cons {c cs p q} (ok : dense k c p q ban = true)
      (rest : Tables k ban cs q) : Tables k ban (c::cs) p

theorem Tables.upper {k ban cs p v w hs} (t : Tables k ban cs p)
    (sche : Scheduled cs) (path : Walk cs v w hs) (hk : v.length = k)
    (act : good ban hs) (seen : Bool) :
    credit cs seen hs ≤ Price.get p seen (rank v) := by
  induction path generalizing p seen with
  | stop => simp [credit,weight,mid]
  | @skip cs c v w hs next ih =>
    cases t with
    | @cons _ _ p q ok rest =>
      have tail : Scheduled cs := (List.nodup_cons.mp sche).2
      rw [credit_skip sche seen next]
      exact (ih rest tail hk act false).trans (dense_leave ok (hk ▸ rank_lt v) seen)
  | @take cs c v u w hs i swap leg next ih =>
    have a := act _ List.mem_cons_self
    have acts : good ban hs := fun h hh => act h (List.mem_cons_of_mem _ hh)
    have b := ih t sche (swap.perm.length_eq.symm.trans hk) acts (seenAfter seen (c.event i))
    cases t with
    | cons ok rest =>
      rw [credit_take, Nat.add_comm]
      exact (Nat.add_le_add_right b _).trans (dense_take ok swap hk leg a seen)

theorem Tables.bound {k a b ban p hs} (t : Tables k ban (columns k a b none 0) p)
    (sche : Scheduled (columns k a b none 0)) (path : Projection k a b none 0 hs)
    (act : good ban hs) : weight hs ≤ Price.get p false (rank (List.range k)) := by
  rw [← credit_cold (columns k a b none 0) hs]
  exact t.upper sche path (List.length_range) act false

theorem good_plain (hs : List Hit) : good false hs := by
  intro h _
  simp [allowed]

theorem good_ban {hs : List Hit} (b : Banned hs) : good true hs := by
  intro h hx
  simp only [allowed,Bool.not_true,Bool.false_or,Bool.not_eq_true']
  exact decide_eq_false (b h hx)
end H30.Cert
