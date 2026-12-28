module
public import H32.Token26
@[expose] public section

/-! A run list starting with gate 14 embeds in the longer alternating
list starting with 13 by inserting an empty first run. Empty tails may
also be added on either face. This lets one bound cover many schedules. -/
namespace H30.Chip
open H30.Finite Finset

def Board.pad (B : Board) (l r : Nat) : Board := ⟨B.k,B.a,B.b,0,l,0,r⟩
def Board.lift (B : Board) (x : Token) : Token := ⟨x.c,B.beginAt x.c+x.j,x.i⟩
def Board.shift (B : Board) (q : Nat × Nat) := (q.1,B.beginAt q.1+q.2)

variable {B : Board} {l r : Nat} {x y : Token} {xs : List Token}

theorem lift_hit (B : Board) (l r : Nat) (x : Token) :
    Token.selected (B.pad l r) (B.lift x) = Token.selected B x := by
  unfold Token.selected Board.gate Board.lift Board.pad
  simp [Board.beginAt]
  rfl

theorem lift_valid (h : Token.valid B x) (left : B.s+B.r ≤ l) (right : B.t+B.u ≤ r) :
    Token.valid (B.pad l r) (B.lift x) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro act
  have := h.2.2 act
  simp only [Board.lift,Board.beginAt,Board.last,Board.pad] at this ⊢
  by_cases q : 15 < x.c <;> simp only [q,ite_true,ite_false] at this ⊢ <;> omega

theorem lift_order (B : Board) (h : Token.order x y) :
    Token.order (B.lift x) (B.lift y) := by
  refine ⟨h.1,?_⟩
  intro ax ay face
  have le := h.2 ax ay face
  have eq : B.beginAt x.c=B.beginAt y.c := by
    change second x.c = second y.c at face
    unfold Board.beginAt second at *
    split <;> split <;> simp_all
  exact Nat.add_le_add (le_of_eq eq) le

theorem lift_record (R : Record B xs) (left : B.s+B.r ≤ l) (right : B.t+B.u ≤ r) :
    Record (B.pad l r) (xs.map B.lift) := by
  constructor
  · rw [List.pairwise_map]
    exact R.order.imp (fun h => lift_order B h)
  · intro z m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact lift_valid (R.fit _ hx) left right
  · have go {v u : List Nat} {zs : List Token} (p : Path v zs u) : Path v (zs.map B.lift) u := by
      induction p with
      | done => exact .done
      | step e _ ih => exact .step e ih
    exact go R.path

theorem lift_counts (B : Board) (l r : Nat) (xs : List Token) :
    tally (B.pad l r) (xs.map B.lift)=tally B xs ∧
    cells (B.pad l r) (xs.map B.lift)=(cells B xs).image B.shift ∧
    code (xs.map B.lift)=code xs := by
  induction xs with
  | nil => simp [tally,cells]
  | cons x xs ih =>
    rw [List.map_cons,code_cons,code_cons,ih.2.2,cells_cons,cells_cons,ih.2.1,lift_hit]
    have count := ih.1
    unfold tally at count ⊢
    have id : (B.lift x).loc = B.shift x.loc := rfl
    have co : stamp (B.lift x).c (B.lift x).i = stamp x.c x.i := rfl
    rw [co,List.countP_cons,List.countP_cons,lift_hit,count,id]
    by_cases h : Token.selected B x=true <;> simp [h]

theorem Covers.pad {v m : Nat} (p : Covers B v m) (left : B.s+B.r ≤ l) (right : B.t+B.u ≤ r) :
    Covers (B.pad l r) v m := by
  obtain ⟨xs,R,w,h⟩ := p
  obtain ⟨e,f,g⟩ := lift_counts B l r xs
  refine ⟨_,lift_record R left right,?_,h.trans g.symm⟩
  rw [e,f]
  exact (Nat.add_le_add_left card_image_le v).trans w

end H30.Chip
