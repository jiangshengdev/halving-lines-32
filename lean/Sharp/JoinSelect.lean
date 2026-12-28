module

public import Sharp.JoinRows

@[expose] public section

/-! A small face that is already below every endpoint-dependent limit
needs no reservoir certificate. Keep only cases requiring the correction. -/
namespace H30.Join

def peak (k e m : Nat) := if m = 1 then 4*k-6+(k-5)*e else 5*k-6
def margin (m : Nat) := if m = 1 then 1 else 3

def deduction (k e m : Nat) (y : List Nat) :=
  let h := (y[0]?).getD 0
  if m = 1 then if h < k-2-e then 0 else 1
  else if h < k-2 then 0 else if h = k-2 then 1 else 3

def target (k e m : Nat) (y : List Nat) := peak k e m - deduction k e m y

theorem floor_le (k e m : Nat) (y : List Nat) :
    peak k e m - margin m ≤ target k e m y := by
  unfold target margin deduction
  dsimp only
  split <;> split <;> (first | omega | split <;> omega)

def Small.estimate (r : Small) (z : Entry) :=
  z.val + Budget.charge r.x (15-r.a) + Budget.charge (Budget.bar r.k r.x) 3

def Small.required (r : Small) (z : Entry) : Bool :=
  decide (peak r.k r.e r.x.length - margin r.x.length < r.estimate z)

def Small.selected (r : Small) : List Arc :=
  (r.entries.filter r.required).flatMap fun z =>
    (List.range r.x.length).map fun t => r.arc z t

def selected := smallTable.flatMap Small.selected
def selectedOK : Prop := ∀ w ∈ selected, w.Sound

theorem selected_member {r : Small} {z : Entry} {t : Nat}
    (m : r ∈ smallTable) (n : z ∈ r.entries) (need : r.required z)
    (l : t < r.x.length) : r.arc z t ∈ selected :=
  List.mem_flatMap.mpr ⟨r,m,List.mem_flatMap.mpr
    ⟨z,List.mem_filter.mpr ⟨n,need⟩,List.mem_map.mpr ⟨t,List.mem_range.mpr l,rfl⟩⟩⟩

end H30.Join
