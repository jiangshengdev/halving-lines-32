module

public import Sharp.AlignBytes

@[expose] public section

/-! A finite post-fixpoint certificate for the reservoir graph.
Every checked cell carries a frame, remaining free departures, remaining
tickets, a subset of the outstanding U cells, and a vector of upper bounds
for all terminal vectors. All nine possible moves have successor witnesses.
The checker verifies every legal move with enough resources. -/

namespace H30.Align.Check
open H28.Finite.Bytes H30.Join

structure Book where
  a : Nat
  k : Nat
  m : Nat
  size : Nat
  row : Nat → Nat
  price : Nat → Nat

def Book.total (b : Book) : Count := ⟨b.k,b.m,12⟩

/-- Nibbles 0 to 2 store left counts. Four 2-bit fields store the visible
colors. The next four bits store phase, departures due and ticket.
The next 24 bits are the required cells, followed by a 16-bit price ID
and nine 16-bit successor IDs. -/
def tone (x : Nat) : Hue := if x=0 then .u else if x=1 then .z else .v

def frame (w : Nat) : Frame :=
  ⟨⟨w &&& 15, (w >>> 4) &&& 15, (w >>> 8) &&& 15⟩,
    tone ((w >>> 12) &&& 3), tone ((w >>> 14) &&& 3),
    tone ((w >>> 16) &&& 3), tone ((w >>> 18) &&& 3), ((w >>> 20) &&& 1) == 1⟩

def owe (w : Nat) := (w >>> 21) &&& 3
def pass (w : Nat) := (w >>> 23) &&& 1
def need (w : Nat) := (w >>> 24) &&& 16777215

def Book.pay (b : Book) (w : Nat) := b.price ((w >>> 48) &&& 65535)

def slot (e : Edge) :=
  match e.g with
  | 12 => e.l.value
  | 13 => 3
  | 14 => 4
  | 15 => 5
  | _ => 6 + e.r.value

def target (w : Nat) (e : Edge) := (w >>> (64+16*slot e)) &&& 65535

def outgoing (f : Frame) : List Edge :=
  [⟨12,.u,f.w⟩,⟨12,.z,f.w⟩,⟨12,.v,f.w⟩,⟨13,f.w,f.x⟩,⟨14,f.x,f.y⟩,
   ⟨15,f.y,f.z⟩,⟨16,f.z,.u⟩,⟨16,f.z,.z⟩,⟨16,f.z,.v⟩]

def weaken (x y : Nat) := (x &&& y) == x

def move (b : Book) (w : Nat) (e : Edge) : Bool :=
  let f := frame w
  if e.legal b.total f && decide (e.low ≤ owe w) && decide (e.ticket ≤ pass w) then
    let i := target w e
    let d := b.row i
    decide (i < b.size) && decide (frame d = e.next f) &&
    owe d + e.low == owe w && pass d + e.ticket == pass w &&
    weaken (need d) (need w) && (need d &&& bandMask (e.note f .u)) == 0 &&
    beats (b.pay w) (b.pay d) e.gain
  else true

def finalTest (b : Book) (w : Nat) : Bool :=
  let f := frame w
  if owe w == 0 && need w == 0 && f.after14 && (f.cut 15).u == 0 then
    (Budget.vectors 12 b.m).all fun y =>
      !startOK b.a b.total.flip y f.flip || decide (0 < score (b.pay w) (index y))
  else true

def checkRow (b : Book) (i : Nat) : Bool :=
  let w := b.row i
  finalTest b w && (outgoing (frame w)).all (move b w)

def Certified (b : Book) := ∀ i, i < b.size → checkRow b i = true

def startTest (b : Book) (r : Arc) (i : Nat) : Bool :=
  let w := b.row i
  let f := frame w
  (r.a == b.a && r.k == b.k && r.b == 12 && r.x.length == b.m && b.a+b.k+b.m == 15) &&
  decide (i < b.size) && startOK b.a b.total r.x f && owe w == f.p.z && pass w == r.ticket &&
  weaken (need w) r.u &&
  (Budget.vectors 12 b.m).all fun y =>
    decide (index y < width) && decide (score (b.pay w) (index y) ≤ r.atEnd y)

def block (b : Book) (atIndex len : Nat) : Bool :=
  (List.range len).all (fun i => checkRow b (atIndex+i))

theorem block_sound {b : Book} {idx len : Nat} (h : block b idx len = true) :
    ∀ i, idx ≤ i → i < idx+len → checkRow b i = true := by
  intro i lo hi
  have q := List.all_eq_true.mp h (i-idx) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using q

end H30.Align.Check
