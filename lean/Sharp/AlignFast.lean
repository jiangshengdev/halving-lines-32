module

public import Sharp.AlignSound

@[expose] public section

/-! Sharing transition checks. The physical frame depends only on the low
21 bits of a cell. Each distinct frame gets a verified descriptor for all
nine moves. Dynamic checks then compare the packed colors literally. -/
namespace H30.Align.Check

def force (n : Nat) (k : Nat → Bool) : Bool :=
  match n with
  | 0 => k 0
  | r+1 => k (r+1)

@[simp] theorem force_eq (n : Nat) (k : Nat → Bool) : force n k = k n := by cases n <;> rfl

structure Bundle where
  book : Book
  count : Nat
  shapes : Nat → Nat

def tag (w : Nat) := w &&& 2097151
def desc (shape act : Nat) := (shape >>> (21+48*act)) &&& 281474976710655
def lowBit (d : Nat) := (d >>> 21) &&& 1
def freeBit (d : Nat) := (d >>> 22) &&& 1
def gainBit (d : Nat) := (d >>> 23) &&& 1
def cellBits (d : Nat) := d >>> 24

def staticEdge (b : Bundle) (s : Nat) (e : Edge) : Bool :=
  if e.legal b.book.total (frame s) then
    let d := desc s (slot e)
    d != 0 && decide (frame d = e.next (frame s)) &&
    lowBit d == e.low && freeBit d == e.ticket && gainBit d == e.gain &&
    cellBits d == bandMask (e.note (frame s) .u)
  else true

def staticTest (b : Bundle) (i : Nat) :=
  force (b.shapes i) fun s => (outgoing (frame s)).all (staticEdge b s)

def fastMove (b : Book) (i w s j : Nat) :=
  force (desc s j) fun d =>
    if d == 0 then true
    else if d == tag w then ((w >>> (64+16*j)) &&& 65535) == i
    else if Nat.ble (lowBit d) (owe w) && Nat.ble (freeBit d) (pass w) then
      let k := (w >>> (64+16*j)) &&& 65535
      force (b.row k) fun q =>
        Nat.blt k b.size && tag q == tag d &&
        owe q + lowBit d == owe w && pass q + freeBit d == pass w &&
        weaken (need q) (need w) && (need q &&& cellBits d) == 0 &&
        beats (b.pay w) (b.pay q) (gainBit d)
    else true

def fastTest (b : Bundle) (i : Nat) : Bool :=
  force (b.book.row i) fun w =>
    let key := w >>> 208
    force (b.shapes key) fun s =>
      Nat.blt key b.count && tag w == tag s && finalTest b.book w &&
      (List.range 9).all (fastMove b.book i w s)

def scan (test : Nat → Bool) (offset len : Nat) :=
  (List.range len).all fun j => test (offset+j)

def Seg (test : Nat → Bool) (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → test i = true

theorem segment {test : Nat → Bool} {offset len : Nat} (ok : scan test offset len = true) :
    Seg test offset (offset+len) := by
  intro i lo hi
  have h := List.all_eq_true.mp ok (i-offset) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using h

theorem together {test : Nat → Bool} {a c d : Nat} (l : Seg test a c) (r : Seg test c d) :
    Seg test a d := by
  intro i lo hi
  by_cases lt : i < c
  · exact l i lo lt
  · exact r i (Nat.le_of_not_lt lt) hi

end H30.Align.Check
