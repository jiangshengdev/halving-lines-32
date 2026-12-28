module

public import Sharp.BudgetCost

@[expose] public section

/-! A three-color relaxation on one tight leg. The permanent residents
are suppressed, leaving two unordered reservoirs and four visible slots.
The left and right groups are called U and V. The free labels are Z.
A change in either invisible reservoir alone is unobservable. Equal U/U
and V/V at gate 12 or 16 are permitted identity steps. -/
namespace H30.Align

inductive Hue where
  | u
  | z
  | v
  deriving DecidableEq, Repr

def Hue.flip : Hue → Hue
  | .u => .v
  | .v => .u
  | .z => .z

def Hue.value : Hue → Nat
  | .u => 0
  | .z => 1
  | .v => 2

def mark (x y : Hue) : Nat := if x=y then 1 else 0

structure Count where
  u : Nat
  z : Nat
  v : Nat
  deriving DecidableEq, Repr

def Count.get (p : Count) : Hue → Nat
  | .u => p.u
  | .z => p.z
  | .v => p.v

def Count.flip (p : Count) : Count := ⟨p.v,p.z,p.u⟩

def Count.add (p : Count) (x : Hue) : Count :=
  ⟨p.u + mark x .u, p.z + mark x .z, p.v + mark x .v⟩

def Count.transfer (p : Count) (x y : Hue) : Count :=
  ⟨p.u + mark y .u - mark x .u, p.z + mark y .z - mark x .z, p.v + mark y .v - mark x .v⟩

structure Frame where
  p : Count
  w : Hue
  x : Hue
  y : Hue
  z : Hue
  after14 : Bool
  deriving DecidableEq, Repr

def Frame.flip (f : Frame) : Frame :=
  ⟨f.p.flip, f.w.flip, f.x.flip, f.y.flip, f.z.flip, !f.after14⟩

def Frame.cut (f : Frame) : Nat → Count
  | 12 => f.p
  | 13 => f.p.add f.w
  | 14 => (f.p.add f.w).add f.x
  | 15 => ((f.p.add f.w).add f.x).add f.y
  | _ => (((f.p.add f.w).add f.x).add f.y).add f.z

structure Edge where
  g : Nat
  l : Hue
  r : Hue
  deriving DecidableEq, Repr

def Edge.legal (e : Edge) (total : Count) (f : Frame) : Bool :=
  decide (e.l.value ≤ e.r.value) &&
    match e.g with
    | 12 => e.r == f.w && decide (0 < f.p.get e.l)
    | 13 => e.l == f.w && e.r == f.x && f.after14
    | 14 => e.l == f.x && e.r == f.y && !f.after14
    | 15 => e.l == f.y && e.r == f.z && f.after14
    | 16 => e.l == f.z && decide ((f.cut 16).get e.r < total.get e.r)
    | _ => false

def Edge.next (e : Edge) (f : Frame) : Frame :=
  match e.g with
  | 12 => {f with p := f.p.transfer e.l e.r, w := e.l}
  | 13 => {f with w := e.r, x := e.l, after14 := false}
  | 14 => {f with x := e.r, y := e.l, after14 := true}
  | 15 => {f with y := e.r, z := e.l, after14 := false}
  | _ => {f with z := e.r}

def Edge.low (e : Edge) : Nat := if e.g = 12 ∧ e.l = .z then 1 else 0

def Edge.ticket (e : Edge) : Nat :=
  if 12 ≤ e.g ∧ e.g ≤ 15 ∧ e.l = .z ∧ e.r = .z then 1 else 0

def Edge.gain (e : Edge) : Nat :=
  if 13 ≤ e.g ∧ e.g ≤ 15 ∧ ¬(e.l = .u ∧ e.r = .u) ∧ ¬(e.l = .v ∧ e.r = .v) then 1 else 0

def Edge.note (e : Edge) (f : Frame) (c : Hue) : List (Nat × Nat) :=
  if 13 ≤ e.g ∧ e.g ≤ 15 ∧ e.l = c ∧ e.r = c then [(e.g,(f.cut e.g).get c)] else []

/-- The move at gate 12 must consume exactly one of the initial free
departures if the departing color is Z. Only visible Z/Z exchanges and
Z/Z at gate 12 debit the allowance, so the ticket bound is one-sided. -/
inductive Run (total : Count) (first : Frame) :
    Frame → List (Nat × Nat) → List (Nat × Nat) → Nat → Nat → Nat → Prop where
  | nil : Run total first first [] [] 0 0 0
  | step {f lu lv score low zz} (before : Run total first f lu lv score low zz)
      (e : Edge) (ok : e.legal total f = true) :
      Run total first (e.next f) (lu ++ e.note f .u) (lv ++ e.note f .v)
        (score + e.gain) (low + e.low) (zz + e.ticket)

/-- The initial free vector gives the positions of Z before a cut
measured among all nonresident labels. No V is present up to gate 15. -/
def initialCount (a : Nat) (x : List Nat) (g : Nat) : Count :=
  let q := Budget.scan (fun i => if a+i+(x[i]?).getD 0 < g then 1 else 0) x.length
  ⟨g-a-q,q,0⟩

def startOK (a : Nat) (total : Count) (x : List Nat) (f : Frame) : Bool :=
  !f.after14 && f.cut 12 == initialCount a x 12 && f.cut 13 == initialCount a x 13 &&
  f.cut 14 == initialCount a x 14 && f.cut 15 == initialCount a x 15 &&
  decide ((f.cut 16).u ≤ total.u) && decide ((f.cut 16).z ≤ total.z) &&
  decide ((f.cut 16).v ≤ total.v)

def AcceptsWords (a k b m ticket : Nat) (x y : List Nat) (u v : List (Nat × Nat))
    (score : Nat) : Prop :=
  ∃ first last spent, startOK a ⟨k,m,b⟩ x first = true ∧
    Run ⟨k,m,b⟩ first last u v score first.p.z spent ∧
    startOK a ⟨b,m,k⟩ y last.flip = true ∧ spent ≤ ticket

def centerMask : List (Nat × Nat) → Nat
  | [] => 0
  | (g,i)::xs => (if g = 14 then (1 <<< i) else 0) ||| centerMask xs

def Accepts (a k b m ticket : Nat) (x y : List Nat) (u v score : Nat) : Prop :=
  ∃ lu lv, AcceptsWords a k b m ticket x y lu lv score ∧ centerMask lu = u ∧ centerMask lv = v

theorem AcceptsWords.project {a k b m ticket score : Nat} {x y : List Nat}
    {u v : List (Nat × Nat)} (run : AcceptsWords a k b m ticket x y u v score) :
    Accepts a k b m ticket x y (centerMask u) (centerMask v) score :=
  ⟨u,v,run,rfl,rfl⟩

end H30.Align
