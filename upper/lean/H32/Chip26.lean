module
public import Sharp.Sparse

@[expose] public section
/-! Column certificates for the two-window calculation. A column is
indexed by c = background on the first arc, c = 31 - background on the
second arc. Only the shifted event is paid. Keep the *unshifted* mask.
All legal ascents are permitted, even those that violate low-gate cuts. -/
namespace H30.Chip
open H30.Finite H30.Cert H30.Cert.Sparse H28.Finite.Bytes H28.Finite.Rank

structure Board where
  k : Nat
  a : Nat
  b : Nat
  s : Nat
  r : Nat
  t : Nat
  u : Nat
  deriving DecidableEq, Repr

def second (c : Nat) : Bool := decide (15 < c)
def depth (c : Nat) := if 15 < c then 31-c else c
def realHit (c i : Nat) : Hit := ⟨second c,depth c+i,i⟩
def active (c i : Nat) : Bool := decide (13 ≤ depth c+i ∧ depth c+i ≤ 14)
def stamp (c i : Nat) := if active c i then (realHit c i).flag else 0

namespace Board
variable (B : Board)
def stop := 32-B.b
def last (c : Nat) := if 15 < c then B.u else B.r
def beginAt (c : Nat) := if 15 < c then B.t else B.s
def gate (c j : Nat) := 13 + (B.beginAt c+j)%2
def pay (c j : Nat) : Col := ⟨second c,depth c+(1-(B.beginAt c+j)%2),B.k,0⟩
def afterCol (c j : Nat) := if c=15 ∨ c+1=B.stop then 0 else j
theorem allowed_all {v w : List Nat} {i : Nat} (e : Asc v i w) (len : v.length=B.k) (c j : Nat) :
    (B.pay c j).allows i = true := by
  have := e.range
  unfold Col.allows
  apply decide_eq_true
  simp only [pay]
  omega
theorem centered (c j i : Nat) :
    ((B.pay c j).event i).g=14 ↔ depth c+i=B.gate c j := by
  simp only [gate,Col.event,pay]
  omega
end Board

abbrev Grid := Nat → Nat → Page
def empty : Page := ⟨0,.nil⟩
def table (B : Board) (rows : List (List Page)) : Grid :=
  fun c j => ((rows[c-B.a]?).getD [])[j]?.getD empty

def skip (k : Nat) (p q : Price) : Bool :=
  let n := fact k
  leAt n (fill n 255) (trim n (down n q)) (trim n p)

theorem skip_ok {k r p q : Nat} (ok : skip k p q = true)
    (hr : r < fact k) (seen : Bool) : Price.get q false r ≤ Price.get p seen r := by
  have g := leAt_sound ok hr (get_fill hr (by decide)) (fun i hi => trim_small hi _)
  rw [get_trim hr,get_trim hr,unit_small (by
    rw [get_down hr]; have := unit_lt q r;omega),get_down hr] at g
  unfold Price.get
  simp only [Bool.toNat_false]
  omega

def flow (T : Nat) (p q : Page) :=
  p.rows.list.all fun e => push T q e.r false e.w 0 e.tags

def swap (B : Board) (T c j : Nat) (p : Page) : Bool :=
  p.rows.list.all fun e =>
    (List.range B.k).all fun i =>
      let t := B.k-i
      let h := (B.pay c j).event i
      !(0 < i) || !openAt t e.r ||
        push T p (e.r + jump t (gap t e.r)) (seenAfter e.seen h)
          (e.w + gain e.seen h) (stamp c i) e.tags

def check (B : Board) (T : Nat) (G : Grid) (c j : Nat) : Bool :=
  let p := G c j
  let q := G (c+1) (B.afterCol c j)
  let u := G c (j+1)
  dense B.k (B.pay c j) p.price q.price false &&
    flow T p q && swap B T c j p &&
    (decide (B.last c ≤ j) || (skip B.k p.price u.price && flow T p u))

def complete (B : Board) (T : Nat) (G : Grid) : Bool :=
  (List.range (B.stop-B.a)).all fun d =>
    let c := B.a+d
    (List.range (B.last c+1)).all fun j => check B T G c j

def beginOK (B : Board) (T : Nat) (G : Grid) :=
  let p := G B.a 0
  decide (Price.get p.price false (rank (List.range B.k)) < T) || startOK B.k p

def endOK (B : Board) (G : Grid) (bands : List Band) := finishOK B.k (G B.stop 0) bands

variable {B : Board} {G : Grid} {T c j r m w : Nat} {s : Bool} {p q : Page}

theorem extract (ok : complete B T G = true)
    (lo : B.a ≤ c) (hi : c < B.stop) (bound : j ≤ B.last c) : check B T G c j = true := by
  have h := List.all_eq_true.mp ok (c-B.a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at h
  exact List.all_eq_true.mp h j (List.mem_range.mpr (by omega))

theorem through (f : flow T p q = true) (leave : Price.get q.price false r ≤ Price.get p.price s r)
    (h : Safe T p r s w m) : Safe T q r false w m := by
  rcases h with low|⟨e,he,rfl,rfl,rfl,hm⟩
  · exact .inl (by omega)
  · simpa using push_sound (List.all_eq_true.mp f e he) hm

theorem next (ok : check B T G c j = true) (hr : r < fact B.k)
    (h : Safe T (G c j) r s w m) : Safe T (G (c+1) (B.afterCol c j)) r false w m := by
  simp only [check,Bool.and_eq_true] at ok
  exact through ok.1.1.2 (dense_leave ok.1.1.1 hr s) h

theorem turn (ok : check B T G c j = true) (lt : j < B.last c) (hr : r < fact B.k)
    (h : Safe T (G c j) r s w m) : Safe T (G c (j+1)) r false w m := by
  have x := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  have z := Bool.and_eq_true_iff.mp (x.resolve_left (by simp [Nat.not_le.mpr lt]))
  exact through z.2 (skip_ok z.1 hr s) h

theorem take (ok : check B T G c j = true) {v u : List Nat} {i : Nat}
    (e : Asc v i u) (len : v.length=B.k)
    (h : Safe T (G c j) (rank v) s w m) :
    Safe T (G c j) (rank u) (seenAfter s ((B.pay c j).event i))
      (w + gain s ((B.pay c j).event i)) (m ||| stamp c i) := by
  rcases h with low|⟨a,ha,er,rfl,rfl,hm⟩
  · left
    have d := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
    have := dense_take d e len (B.allowed_all e len _ _) (by simp [allowed]) s
    omega
  · have f := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    have hi : i < B.k := len ▸ e.range.2
    have go := List.all_eq_true.mp (List.all_eq_true.mp f a ha) i (List.mem_range.mpr hi)
    obtain ⟨ho,_,_,hu⟩ := move (oldAsc e) len
    simp only [er,e.range.1,ho,Bool.not_true,Bool.false_or,decide_true] at go
    rw [hu]
    exact push_sound go hm

theorem initial (ok : beginOK B T G = true) :
    Safe T (G B.a 0) (rank (List.range B.k)) false 0 0 := by
  rcases Bool.or_eq_true_iff.mp ok with a|b
  · exact .inl (by rw [Nat.zero_add];exact of_decide_eq_true a)
  · obtain ⟨e,he,h⟩ := List.any_eq_true.mp b
    simp only [Row.matches,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
    exact .inr ⟨e,he,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

def Result (T : Nat) (bands : List Band) (w m : Nat) : Prop :=
  w<T ∨ ∃ b ∈ bands, w=b.w ∧ m ∈ b.tags

theorem finish {bands : List Band} (ok : endOK B G bands = true)
    (h : Safe T (G B.stop 0) (rank (List.range B.k).reverse) false w m) :
    Result T bands w m := by
  rcases h with low|⟨f,hf,hr,hc,hw,hm⟩
  · exact .inl (by omega)
  have out := List.all_eq_true.mp ok f hf
  simp only [hr,hc,bne_self_eq_false,Bool.false_or] at out
  obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp out
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  exact .inr ⟨b,hb,hw.symm.trans eq.1.symm,eq.2.symm ▸ hm⟩

def Certified (B : Board) (T : Nat) (bands : List Band) : Prop :=
  ∃ G : Grid, complete B T G = true ∧ beginOK B T G = true ∧ endOK B G bands = true

end H30.Chip
