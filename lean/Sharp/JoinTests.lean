module

public import Sharp.JoinSelect
public import Sharp.JoinTerminal
public import Sharp.Cases

@[expose] public section

/-!
Besides the per-mask upper bounds, the combination requires coverage
of the two small-group faces and a final inequality for each terminal
free vector of the large group. No identification of the two trajectories'
free/free tickets is necessary for checking the corrected individual gains.
-/
namespace H30.Join

def base (a m t : Nat) := 3*(14-a) + Lengths.pairs m + t

def adjusted (r : Small) (z : Entry) (t : Nat) (y : List Nat) : Bool :=
  let h := target r.k r.e r.x.length y
  let v := (r.arc z t).atEnd y
  decide (r.estimate z ≤ h) || v == 0 ||
    decide (z.val + v + Budget.charge (Budget.bar r.k r.x) 3 + r.x.length*(15-r.a) ≤
      h + base r.a r.x.length t + Budget.charge y (15-r.a) + 1)

def verifyAdjustments (r : Small) : Bool :=
  r.entries.all fun z =>
    !r.required z ||
    (List.range r.x.length).all fun t =>
      (Budget.vectors 12 r.x.length).all (adjusted r z t)

/-- The first small group is read on the reversed triple. Its bound
from the original sorted triple uses the complementary free vector.
The second small group is already in the desired orientation. -/
def available (flipped : Bool) (k a e : Nat) (x : List Nat) :=
  if flipped then Budget.cap k 12 a 0 e (Budget.bar k x)
  else Budget.cap k a 12 e 0 x

def fromGain (k a gain : Nat) (x : List Nat) :=
  gain - Budget.charge x (15-a) - Budget.charge (Budget.bar k x) 3

def covers (k a e : Nat) (x : List Nat) (lo hi : Nat) (r : Small) : Bool :=
  r.k == k && r.a == a && r.e == e && r.x == x &&
    decide (r.cutoff ≤ lo) && decide (hi ≤ r.limit)

def lookupOK (flipped : Bool) (m k a e gain : Nat) : Bool :=
  (Budget.vectors k m).all fun x =>
    let lo := fromGain k a gain x
    let hi := available flipped k a e x
    decide (hi < lo) || smallTable.any (covers k a e x lo hi)

def endpoint (q : Budget.Active) (x : List Nat) : Bool :=
  let y := Budget.bar q.c x
  decide (finish q.c q.b q.a q.ce q.cf x +
    Budget.charge x (15-q.b) + Budget.charge y (15-q.a) +
    target q.a q.af q.m x + target q.b q.be q.m y < Budget.need q.m)

def verifyEnd (q : Budget.Active) : Bool :=
  q.c == 12 && q.ae == 0 && q.bf == 0 &&
    lookupOK true q.m q.a q.b q.af (q.ga-q.slack) &&
    lookupOK false q.m q.b q.a q.be (q.gb-q.slack) &&
    (Budget.vectors q.c q.m).all (endpoint q)

end H30.Join
