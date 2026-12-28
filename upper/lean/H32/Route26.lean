module
public import H32.Token26
@[expose] public section

/-! Sort the projected word by column. The active subsequence remains in
time order. The translation of adjacent exchanges follows H30.Translate. -/
namespace H30.Chip
open H30.Finite
variable {k i : Nat} {p q : Nat → Nat} {B : Board} {x y : Token} {xs ys : List Token}

private def state (k : Nat) (p : Nat → Nat) := (List.range k).map p

private theorem ascend (lo : 1 ≤ i) (hi : i < k) (rise : p (i-1) < p i) :
    Asc (state k p) i (state k (Commute.swap i p)) := by
  cases i with
  | zero => omega
  | succ n =>
    let r := (List.range (k-(n+2))).map (fun z => n+2+z)
    have split : List.range k = List.range n ++ n :: (n+1) :: r := by
      calc
        _ = List.range (n+2 + (k-(n+2))) := congrArg List.range (by omega)
        _ = _ := by
          rw [List.range_add, List.range_succ, List.range_succ,
            List.append_assoc, List.append_assoc]
          rfl
    have left : (List.range n).map (Commute.swap (n+1) p) = (List.range n).map p := by
      apply List.map_congr_left
      intro z hz
      rw [List.mem_range] at hz
      simp only [Commute.swap, ite_eq_right (show z ≠ n+1-1 by omega),
        ite_eq_right (show z ≠ n+1 by omega)]
    have right : r.map (Commute.swap (n+1) p) = r.map p := by
      apply List.map_congr_left
      intro z hz
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      simp only [Commute.swap, ite_eq_right (show n+2+u ≠ n+1-1 by omega),
        ite_eq_right (show n+2+u ≠ n+1 by omega)]
    have step := Asc.mk ((List.range n).map p) (r.map p) rise
    rw [List.length_map, List.length_range] at step
    simp only [state, split, List.map_append, List.map_cons, left, right]
    simpa [Commute.swap] using step

private theorem from_commute (path : Commute.Walk k Token.i p xs q) :
    Path (state k p) xs (state k q) := by
  induction path with
  | nil => exact .done
  | cons lo hi rise _ ih => exact .step (ascend lo hi rise) ih

def Token.early (x y : Token) :=
  (y.c<x.c → x.i+1<y.i ∨ y.i+1<x.i) ∧
  (active x.c x.i → active y.c y.i → x.c ≤ y.c ∧
    (second x.c=second y.c → x.j≤y.j))

def live (x : Token) := active x.c x.i
def inTime (x y : Token) := second x.c = second y.c → x.j ≤ y.j

theorem ordered_live (xs : List Token) :
    (xs.filter live).Pairwise inTime ↔
      xs.Pairwise (fun x y => live x → live y → inTime x y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases b : live x=true
    · simp only [List.filter_cons,b,ite_true,List.pairwise_cons,ih,List.mem_filter,true_implies]
      exact and_congr_left fun _ => ⟨fun h y hy act => h y ⟨hy,act⟩,fun h y m => h y m.1 m.2⟩
    · simp [b,ih]

theorem arrange (start : ∀ i, i < B.k → p i = i)
    (finish : ∀ i, i < B.k → q i = B.k-1-i)
    (walk : Commute.Walk B.k Token.i p xs q)
    (order : xs.Pairwise Token.early)
    (valid : ∀ x ∈ xs, Token.valid B x) :
    ∃ ys, xs.Perm ys ∧ Record B ys ∧ code xs = code ys := by
  obtain ⟨ys,perm,sorted,path,stable⟩ :=
    walk.stable_sort (key:=Token.c) (order.imp fun h => h.1)
  have keep := stable.filter_eq perm live
    (order.imp fun h a b => (h.2 a b).1) sorted
  have chrono : ys.Pairwise (fun x y => live x → live y → inTime x y) := by
    rw [← ordered_live,←keep,ordered_live]
    exact order.imp fun h a b => (h.2 a b).2
  have both := sorted.and chrono
  have st := from_commute path
  have left : state B.k p = List.range B.k := by
    apply List.ext_getElem (by simp [state])
    intro i _ hi
    simp only [state, List.getElem_map, List.getElem_range]
    exact start i (by simpa using hi)
  have right : state B.k q = (List.range B.k).reverse := by
    apply List.ext_getElem (by simp [state])
    intro i _ hi
    simp only [state, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_range]
    exact finish i (by simpa using hi)
  rw [left,right] at st
  refine ⟨ys,perm,⟨both,fun x hx => valid x (perm.mem_iff.mpr hx),st⟩,?_⟩
  change mask ((xs.filter live).map (fun x => realHit x.c x.i)) = mask ((ys.filter live).map (fun x => realHit x.c x.i))
  rw [keep]

theorem cells_le (B : Board) (xs : List Token) : (cells B xs).card ≤ tally B xs := by
  unfold cells tally
  exact (List.toFinset_card_le _).trans (by simp [List.countP_eq_length_filter])

theorem arranged {v : Nat} (start : ∀ i, i < B.k → p i = i)
    (finish : ∀ i, i < B.k → q i = B.k-1-i)
    (walk : Commute.Walk B.k Token.i p xs q)
    (order : xs.Pairwise Token.early)
    (valid : ∀ x ∈ xs, Token.valid B x)
    (value : v ≤ 2*tally B xs - (cells B xs).card) : Covers B v (code xs) := by
  obtain ⟨ys,perm,rec,eq⟩ := arrange start finish walk order valid
  refine ⟨ys,rec,?_,eq⟩
  have h : cells B xs = cells B ys := by
    ext z
    simp only [cells,List.mem_toFinset]
    exact ((perm.filter _).map _).mem_iff
  have e : tally B xs=tally B ys := perm.countP_eq _
  have := cells_le B ys
  rw [h,e] at value
  omega

end H30.Chip
