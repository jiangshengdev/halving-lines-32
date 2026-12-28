module

public import Sharp.JoinTests

@[expose] public section

/-! Separate cross-check against the 49 rows in supplement/data/residual.json.
The main proof tests every vector of every active case. It does not assume
that the historical residual rows exhaust those vectors. -/
namespace H30.Join
open H30.Finite

structure Residual where
  a : Nat
  b : Nat
  x : List Nat
  y : List Nat
  prior : Nat
  needed : Nat
  upper : Nat
  weighted : Bool
  deriving DecidableEq

def rows : List Residual := [
  ⟨5,8,[2,7],[5,10],43,43,41,true⟩,
  ⟨5,8,[2,8],[4,10],44,44,42,true⟩,
  ⟨5,8,[2,9],[3,10],45,45,43,true⟩,
  ⟨5,8,[2,10],[2,10],46,46,44,true⟩,
  ⟨5,8,[3,7],[5,9],43,43,41,true⟩,
  ⟨5,8,[3,8],[4,9],44,44,42,true⟩,
  ⟨5,8,[3,9],[3,9],45,45,43,true⟩,
  ⟨6,7,[0,8],[4,12],46,46,45,true⟩,
  ⟨6,7,[0,9],[3,12],47,47,46,true⟩,
  ⟨6,7,[0,10],[2,12],48,48,47,true⟩,
  ⟨6,7,[0,11],[1,12],49,49,48,true⟩,
  ⟨6,7,[0,12],[0,12],50,50,49,true⟩,
  ⟨6,7,[1,7],[5,11],45,45,44,true⟩,
  ⟨6,7,[1,8],[4,11],46,45,44,true⟩,
  ⟨6,7,[1,9],[3,11],47,46,45,true⟩,
  ⟨6,7,[1,10],[2,11],48,47,46,true⟩,
  ⟨6,7,[1,11],[1,11],49,48,47,true⟩,
  ⟨6,7,[1,12],[0,11],49,49,48,true⟩,
  ⟨6,7,[2,7],[5,10],45,44,43,true⟩,
  ⟨6,7,[2,8],[4,10],46,44,43,true⟩,
  ⟨6,7,[2,9],[3,10],47,45,44,true⟩,
  ⟨6,7,[2,10],[2,10],48,46,45,true⟩,
  ⟨6,7,[2,11],[1,10],48,47,46,true⟩,
  ⟨6,7,[2,12],[0,10],48,48,47,true⟩,
  ⟨6,7,[3,3],[9,9],45,45,43,false⟩,
  ⟨6,7,[3,4],[8,9],45,45,43,false⟩,
  ⟨6,7,[3,6],[6,9],45,45,43,false⟩,
  ⟨6,7,[3,7],[5,9],45,43,42,true⟩,
  ⟨6,7,[3,8],[4,9],46,43,42,true⟩,
  ⟨6,7,[3,9],[3,9],47,44,43,true⟩,
  ⟨6,7,[3,10],[2,9],47,45,44,true⟩,
  ⟨6,7,[3,11],[1,9],47,46,45,true⟩,
  ⟨6,7,[3,12],[0,9],47,47,46,true⟩,
  ⟨6,7,[4,4],[8,8],45,45,43,false⟩,
  ⟨6,7,[4,6],[6,8],45,45,43,false⟩,
  ⟨6,7,[4,7],[5,8],45,43,42,true⟩,
  ⟨6,7,[4,8],[4,8],46,43,42,true⟩,
  ⟨6,7,[4,9],[3,8],46,44,43,true⟩,
  ⟨6,7,[4,10],[2,8],46,45,44,true⟩,
  ⟨6,7,[4,11],[1,8],46,46,45,true⟩,
  ⟨6,7,[5,7],[5,7],45,45,44,false⟩,
  ⟨6,7,[5,8],[4,7],46,45,44,false⟩,
  ⟨6,7,[5,9],[3,7],46,46,44,false⟩,
  ⟨6,7,[7,7],[5,5],45,45,44,false⟩,
  ⟨6,7,[7,8],[4,5],46,45,44,false⟩,
  ⟨6,7,[7,9],[3,5],46,46,44,false⟩,
  ⟨6,7,[8,8],[4,4],46,46,44,false⟩,
  ⟨6,7,[8,9],[3,4],46,46,44,false⟩,
  ⟨6,7,[9,9],[3,3],47,47,44,false⟩]

def Residual.offer (r : Residual) : Bool :=
  if r.weighted then
    weights.any (fun w => w.fits 12 r.b r.a 0 0 r.x r.y &&
      decide (w.adjusted r.x r.y ≤ r.upper))
  else
    extras.any (fun w => w.direct 12 r.b r.a 0 0 r.x r.y && decide (w.price ≤ r.upper))

def Residual.check (r : Residual) : Bool :=
  r.offer && r.y == Budget.bar 12 r.x && decide (r.upper < r.needed) &&
  decide (r.needed ≤ r.prior) &&
  decide (r.upper + Budget.charge r.x (15-r.b) + Budget.charge r.y (15-r.a) +
      target r.a 0 2 r.x + target r.b 0 2 r.y < Budget.need 2)

set_option maxHeartbeats 0 in
theorem row_checks : rows.all Residual.check = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem row_sizes : rows.length = 49 ∧ (rows.filter (·.weighted)).length = 35 ∧
    (rows.filter (fun r => !r.weighted)).length = 14 ∧
    (rows.filter (fun r => r.a == 5)).length = 7 ∧
    (rows.filter (fun r => r.a == 6)).length = 42 ∧
    (rows.map fun r => (r.a,r.b,r.x)).Nodup := by decide +kernel

def Residual.closed (r : Residual) : Prop :=
  r.y = Budget.bar 12 r.x ∧ r.upper < r.needed ∧ r.needed ≤ r.prior ∧
    r.upper + Budget.charge r.x (15-r.b) + Budget.charge r.y (15-r.a) +
      target r.a 0 2 r.x + target r.b 0 2 r.y < Budget.need 2 ∧
    ∀ {hs : List Hit}, Projection 12 r.b r.a none 0 hs →
      capOnBothSides r.b r.a r.x r.y hs → faceLow false hs = 0 → faceLow true hs = 0 →
      (r.weighted = true → strictOnBothSides hs) → three hs ≤ r.upper

theorem rows_of_terminal (good : terminalOK) : ∀ r ∈ rows, r.closed := by
  intro r mem
  have test := List.all_eq_true.mp row_checks _ mem
  simp only [Residual.check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨offer,bar⟩,smaller⟩,old⟩,target⟩ := test
  refine ⟨bar,smaller,old,target,?_⟩
  intro hs path caps left right strict
  unfold Residual.offer at offer
  split at offer
  next yes =>
    obtain ⟨w,mw,fit⟩ := List.any_eq_true.mp offer
    simp only [Weighted.fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fit
    obtain ⟨⟨⟨⟨⟨⟨⟨k,a⟩,b⟩,_⟩,_⟩,x⟩,y⟩,price⟩ := fit
    have p : Projection w.k w.a w.b none 0 hs := by rwa [k,a,b]
    have cap : capOnBothSides w.a w.b r.x r.y hs := by rwa [a,b]
    exact (good.2 w mw p cap x y left right (strict yes)).trans price
  next =>
    obtain ⟨w,mw,fit⟩ := List.any_eq_true.mp offer
    obtain ⟨direct,price⟩ := Bool.and_eq_true_iff.mp fit
    exact (Budget.Box.from_direct (good.1 w mw) direct path caps left right).trans
      (of_decide_eq_true price)

end H30.Join
