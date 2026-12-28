module

public import Sharp.JoinData

@[expose] public section

namespace H30.Join

def arcs : List Arc := smallTable.flatMap Small.arcs

def arcOK : Prop := ∀ r ∈ arcs, r.Sound

theorem arc_member {r : Small} {z : Entry} {t : Nat}
    (m : r ∈ smallTable) (n : z ∈ r.entries) (l : t < r.x.length) : r.arc z t ∈ arcs :=
  List.mem_flatMap.mpr ⟨r,m,List.mem_flatMap.mpr
    ⟨z,n,List.mem_map.mpr ⟨t,List.mem_range.mpr l,rfl⟩⟩⟩

end H30.Join
