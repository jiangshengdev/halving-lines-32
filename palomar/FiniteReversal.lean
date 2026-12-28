module

public import H30.Counting
public import H30.Schedule

@[expose] public section

/-!
A finite list of adjacent-transposition indices is enough. Reversal in
exactly n(n-1)/2 slots implies that every position in the list performs
a genuine swap and every pair crosses just once. Neither condition nor
a pre-existing periodic extension is an input to the theorem.
-/
namespace H30.Literal
open Finset
open scoped Classical

/-- Positions start at zero. An entry g exchanges positions g-1 and g.
An out-of-range entry does nothing. -/
def swapAt (n g x : Nat) : Nat :=
  if 0 < g ∧ g < n then
    if x+1 = g then g else if x = g then g-1 else x
  else x

def entry (q : List Nat) (t : Nat) := q[t]?.getD 0

def pos (n : Nat) (q : List Nat) : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => swapAt n (entry q t) (pos n q t x)

variable {n t x y z v : Nat} {q : List Nat}

theorem involutive (n g x : Nat) : swapAt n g (swapAt n g x) = x := by
  by_cases h : 0 < g ∧ g < n
  · simp only [swapAt, ite_eq_left h]
    split_ifs <;> omega
  · simp only [swapAt, ite_eq_right h]

theorem pos_inj (n : Nat) (q : List Nat) (t : Nat) : Function.Injective (pos n q t) := by
  induction t with
  | zero => exact fun _ _ h => h
  | succ t ih =>
    intro x y h
    simp only [pos] at h
    have e := congrArg (swapAt n (entry q t)) h
    rw [involutive, involutive] at e
    exact ih e

theorem bounded (q : List Nat) (t : Nat) (h : x < n) : pos n q t x < n := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [pos]
    unfold swapAt
    split_ifs <;> omega

def turns (n : Nat) (q : List Nat) (t x y : Nat) : Prop :=
  pos n q t x < pos n q t y ∧ pos n q (t+1) y < pos n q (t+1) x

theorem at_gate (h : turns n q t x y) :
    pos n q t x + 1 = entry q t ∧ pos n q t y = entry q t := by
  obtain ⟨a,b⟩ := h
  rw [pos, pos] at b
  unfold swapAt at b
  split_ifs at b <;> omega

theorem single (h : turns n q t x y) (k : turns n q t z v) : x = z ∧ y = v := by
  obtain ⟨a,b⟩ := at_gate h
  obtain ⟨c,d⟩ := at_gate k
  exact ⟨pos_inj n q t (by omega),pos_inj n q t (b.trans d.symm)⟩

def pairs (n : Nat) := (range n).offDiag.filter (fun p => p.1 < p.2)

theorem pairs_card (n : Nat) : 2*(pairs n).card = n*n-n := by
  let S := (range n).offDiag
  have c : (S.filter (fun p => ¬ p.1 < p.2)).card = (pairs n).card := by
    apply card_nbij' Prod.swap Prod.swap
    · rintro ⟨x,y⟩ h
      change (x,y) ∈ (S.filter (fun p => ¬ p.1 < p.2)) at h
      change (y,x) ∈ pairs n
      simp only [S,pairs,mem_filter,mem_offDiag] at h ⊢
      exact ⟨⟨h.1.2.1,h.1.1,Ne.symm h.1.2.2⟩,by omega⟩
    · rintro ⟨x,y⟩ h
      change (x,y) ∈ pairs n at h
      change (y,x) ∈ (S.filter (fun p => ¬ p.1 < p.2))
      simp only [S,pairs,mem_filter,mem_offDiag] at h ⊢
      exact ⟨⟨h.1.2.1,h.1.1,Ne.symm h.1.2.2⟩,by omega⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have a := card_filter_add_card_filter_not (s:=S) (fun p => p.1 < p.2)
  rw [c,show S.card = n*n-n by simp only [S,offDiag_card,card_range]] at a
  change (pairs n).card + (pairs n).card = _ at a
  omega

structure Reversal (n : Nat) (q : List Nat) : Prop where
  positive : 0 < q.length
  minimal : 2*q.length = n*n-n
  finish : ∀ x < n, pos n q q.length x + x + 1 = n

namespace Reversal
variable (V : Reversal n q)
include V

theorem cross (xy : x < y) (yn : y < n) : ∃ i, i < q.length ∧ turns n q i x y := by
  have a := V.finish x (by omega)
  have b := V.finish y yn
  obtain ⟨i,h,first⟩ := firstHit (fun i => pos n q i y < pos n q i x)
    ⟨q.length,by omega⟩
  have u := first q.length (by omega)
  cases i with
  | zero => simp only [pos] at h; omega
  | succ i =>
    refine ⟨i,by omega,?_,h⟩
    have ne := (pos_inj n q i).ne (Nat.ne_of_lt xy)
    rcases lt_or_gt_of_ne ne with smaller|larger
    · exact smaller
    · have := first i larger
      omega

noncomputable def time (x y : Nat) : Nat :=
  if h : x < y ∧ y < n then (V.cross h.1 h.2).choose else 0

theorem spec (xy : x < y) (yn : y < n) :
    V.time x y < q.length ∧ turns n q (V.time x y) x y := by
  rw [time, dite_eq_left (And.intro xy yn)]
  exact (V.cross xy yn).choose_spec

theorem time_inj (xy : x < y) (yn : y < n) (zv : z < v) (vn : v < n)
    (eq : V.time x y = V.time z v) : x = z ∧ y = v := by
  have h := (V.spec xy yn).2
  rw [eq] at h
  exact single h (V.spec zv vn).2

theorem onto (ht : t < q.length) :
    ∃ x y, x < y ∧ y < n ∧ V.time x y = t := by
  let f := fun p : Nat × Nat => V.time p.1 p.2
  have eq : (pairs n).image f = range q.length := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hi
      simp only [pairs,mem_filter,mem_offDiag,mem_range] at h
      exact mem_range.mpr (V.spec h.2 h.1.2.1).1
    · have inj : Set.InjOn f ↑(pairs n) := by
        rintro ⟨a,b⟩ ha ⟨c,d⟩ hc h
        change (a,b) ∈ pairs n at ha
        change (c,d) ∈ pairs n at hc
        simp only [pairs,mem_filter,mem_offDiag,mem_range] at ha hc
        have e := V.time_inj ha.2 ha.1.2.1 hc.2 hc.1.2.1 h
        exact Prod.ext e.1 e.2
      rw [card_image_of_injOn inj,card_range]
      have := V.minimal
      have := pairs_card n
      omega
  have h : t ∈ (pairs n).image f := eq ▸ mem_range.mpr ht
  obtain ⟨⟨a,b⟩,ha,h⟩ := mem_image.mp h
  simp only [pairs,mem_filter,mem_offDiag,mem_range] at ha
  exact ⟨a,b,ha.2,ha.1.2.1,h⟩

theorem each (ht : t < q.length) (h : turns n q t x y) :
    x < y ∧ y < n ∧ V.time x y = t := by
  obtain ⟨a,b,ab,bn,eq⟩ := V.onto ht
  have step := (V.spec ab bn).2
  rw [eq] at step
  obtain ⟨rfl,rfl⟩ := single h step
  exact ⟨ab,bn,eq⟩

theorem order (xy : x < y) (yn : y < n) (ht : t ≤ q.length) :
    pos n q t x < pos n q t y ↔ t ≤ V.time x y := by
  induction t with
  | zero => exact iff_of_true xy (Nat.zero_le _)
  | succ t ih =>
    have tick : t < q.length := ht
    have before := ih tick.le
    have ne := (pos_inj n q t).ne (Nat.ne_of_lt xy)
    have ne' := (pos_inj n q (t+1)).ne (Nat.ne_of_lt xy)
    constructor
    · intro a
      by_cases e : t = V.time x y
      · rw [e] at a
        exact (Nat.lt_asymm a (V.spec xy yn).2.2).elim
      have prev : pos n q t x < pos n q t y := by
        rcases lt_or_gt_of_ne ne with up|down
        · exact up
        · have := (V.each tick ⟨down,a⟩).1
          omega
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (before.mp prev) e)
    · intro a
      rcases lt_or_gt_of_ne ne' with up|down
      · exact up
      · have prev := before.mpr (show t ≤ V.time x y by omega)
        have := (V.each tick ⟨prev,down⟩).2.2
        omega

theorem between (xy : x < y) (yz : y < z) (zn : z < n) :
    (V.time x y < V.time x z ∧ V.time x z < V.time y z) ∨
    (V.time y z < V.time x z ∧ V.time x z < V.time x y) := by
  have xz := lt_trans xy yz
  have yn := lt_trans yz zn
  have ne₁ : V.time x y ≠ V.time x z :=
    fun e => (Nat.ne_of_lt yz) (V.time_inj xy yn xz zn e).2
  have ne₂ : V.time y z ≠ V.time x z :=
    fun e => (Nat.ne_of_lt xy) (V.time_inj yz zn xz zn e).1.symm
  have now := (V.spec xz zn).1
  obtain ⟨l,r⟩ := (V.spec xz zn).2
  have a := V.order xy yn now.le
  have b := V.order yz zn now.le
  have following : V.time x z + 1 ≤ q.length := now
  have c := V.order xy yn following
  have d := V.order yz zn following
  omega

noncomputable def schedule : Schedule (fun i => i ∈ range n) where
  base x y := x < y ∧ y < n
  domain h := ⟨mem_range.mpr (lt_trans h.1 h.2),mem_range.mpr h.2⟩
  asymm h k := Nat.lt_asymm h.1 k.1
  trans h k := ⟨lt_trans h.1 k.1,k.2⟩
  total hx hy ne := (lt_or_gt_of_ne ne).imp (fun h => ⟨h,mem_range.mp hy⟩)
    (fun h => ⟨h,mem_range.mp hx⟩)
  L := q.length
  length := V.positive
  time := V.time
  valid h := (V.spec h.1 h.2).1
  inj h k := V.time_inj h.1 h.2 k.1 k.2
  between h k := V.between h.1 k.1 k.2

noncomputable abbrev sweep : Sweep (range n) := V.schedule.word

theorem agrees (ht : t ≤ q.length) (xn : x < n) (yn : y < n) :
    V.sweep.R t x y ↔ pos n q t x < pos n q t y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (V.schedule.first_half ht x y).trans
      ((V.schedule.fwd ⟨h,yn⟩).trans (V.order h yn ht).symm)
  · subst y
    exact iff_of_false (fun e => V.sweep.asymm e e) (Nat.lt_irrefl _)
  · have rev : V.sweep.R t y x ↔ pos n q t y < pos n q t x :=
      (V.schedule.first_half ht y x).trans
        ((V.schedule.fwd ⟨h,xn⟩).trans (V.order h xn ht).symm)
    have ne := (pos_inj n q t).ne (Nat.ne_of_lt h)
    rw [← V.sweep.flip (mem_range.mpr yn) (mem_range.mpr xn) (Nat.ne_of_lt h), rev]
    omega

theorem rank_eq (ht : t ≤ q.length) (yn : y < n) :
    V.sweep.rank t y = pos n q t y := by
  have img : (range n).image (pos n q t) = range n := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (bounded q t (mem_range.mp hx))
    · rw [card_image_of_injective _ (pos_inj n q t)]
  have below : (V.sweep.below t y).image (pos n q t) = range (pos n q t y) := by
    ext i
    rw [mem_range,mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨m,rel⟩ := mem_filter.mp hx
      exact (V.agrees ht (mem_range.mp m) yn).mp rel
    · intro hi
      have mem := mem_range.mpr (lt_trans hi (bounded q t yn))
      rw [← img] at mem
      obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
      exact ⟨x,mem_filter.mpr ⟨hx,(V.agrees ht (mem_range.mp hx) yn).mpr hi⟩,rfl⟩
  have size := congrArg Finset.card below
  rw [card_range,card_image_of_injective _ (pos_inj n q t)] at size
  exact size

theorem event_eq (ht : t < q.length) (P : Nat → Prop) :
    V.sweep.event P t = hit (P (entry q t)) := by
  obtain ⟨a,b,ab,bn,eq⟩ := V.onto ht
  have step : V.sweep.step t a b :=
    (V.schedule.switch_first ht).mpr ⟨⟨ab,bn⟩,eq⟩
  have turn := (V.spec ab bn).2
  rw [eq] at turn
  rw [V.sweep.event_of_step step,V.rank_eq ht.le bn,(at_gate turn).2]

end Reversal

theorem count_entries (q : List Nat) (g : Nat) :
    span 0 q.length (fun t => hit (entry q t = g)) = q.count g := by
  induction q with
  | nil => simp
  | cons a q ih =>
    let f := fun t => hit (entry (a::q) t = g)
    have first : f 0 = hit (a = g) := rfl
    have tail : span 1 (q.length+1) f = q.count g := by
      have sh := span.shift (Nat.zero_le q.length) 1 f
      rw [Nat.zero_add] at sh
      refine sh.trans (Eq.trans ?_ ih)
      apply span.ext (Nat.zero_le q.length)
      intro t _ _
      simp only [f,entry,List.getElem?_cons_succ]
    change span 0 (q.length+1) f = _
    rw [← span.join (by decide : 0 ≤ 1) (by omega),span.one,first,tail,List.count_cons]
    by_cases h : a = g
    · simp [h,hit_yes, Nat.add_comm]
    · simp [h,hit_no]

/-- A literal reduced reversal list lifts to the full sweep model with
every gate count preserved. The length and final order suffice. -/
theorem to_sweep {n : Nat} {q : List Nat} (V : Reversal n q) :
    ∃ w : Sweep (range n), ∀ g, w.count (fun i => i = g) = q.count g := by
  refine ⟨V.sweep,fun g => ?_⟩
  rw [← count_entries]
  exact span.ext (Nat.zero_le q.length) fun t _ lt => V.event_eq lt _

theorem to_sweep30 (q : List Nat) (size : q.length = 435)
    (finish : ∀ x < 30, pos 30 q 435 x + x = 29) :
    ∃ w : Sweep (range 30), ∀ g, w.count (fun i => i = g) = q.count g := by
  apply to_sweep
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  rw [size]
  have := finish x hx
  omega

end H30.Literal
