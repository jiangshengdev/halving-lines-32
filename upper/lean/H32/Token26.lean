module
public import H32.Chip26
public import Sharp.SortStable
@[expose] public section

/-! A token records column, run and local index. Only heights 13 and 14
need a chronological run index. Every other swap still takes part in
the actual permutation path. -/
namespace H30.Chip
open H30.Finite H30.Cert.Sparse
open Finset

structure Token where
  c : Nat
  j : Nat
  i : Nat
  deriving DecidableEq, Repr

namespace Token
def order (x y : Token) := x.c ≤ y.c ∧
  (active x.c x.i → active y.c y.i → second x.c = second y.c → x.j ≤ y.j)
def valid (B : Board) (x : Token) := B.a ≤ x.c ∧ x.c < B.stop ∧
  (active x.c x.i → x.j ≤ B.last x.c)
def selected (B : Board) (x : Token) := decide (depth x.c+x.i=B.gate x.c x.j)
def loc (x : Token) := (x.c,x.j)
theorem relevant {B : Board} {x : Token} (h : selected B x = true) : active x.c x.i = true := by
  have eq := of_decide_eq_true h
  unfold Board.gate at eq
  unfold active
  apply decide_eq_true
  omega
end Token

def tally (B : Board) (xs : List Token) := xs.countP (Token.selected B)
def cells (B : Board) (xs : List Token) := ((xs.filter (Token.selected B)).map Token.loc).toFinset
def events (xs : List Token) := (xs.filter (fun x => active x.c x.i)).map (fun x => realHit x.c x.i)
def code (xs : List Token) := mask (events xs)
def bonus (B : Board) (xs : List Token) (c j : Nat) (hot : Bool) :=
  if hot=true ∧ (c,j) ∈ cells B xs then 1 else 0

inductive Path : List Nat → List Token → List Nat → Prop where
  | done {v : List Nat} : Path v [] v
  | step {v u w : List Nat} {x : Token} {xs : List Token}
      (asc : Asc v x.i u) (rest : Path u xs w) : Path v (x::xs) w

structure Record (B : Board) (xs : List Token) : Prop where
  order : xs.Pairwise Token.order
  fit : ∀ x ∈ xs, Token.valid B x
  path : Path (List.range B.k) xs (List.range B.k).reverse

def Covers (B : Board) (v m : Nat) := ∃ xs, Record B xs ∧
  v + (cells B xs).card ≤ 2*tally B xs ∧ m=code xs

variable {B : Board} {x : Token} {xs : List Token} {c j : Nat} {hot : Bool}
theorem code_cons (x : Token) (xs : List Token) :
    code (x::xs) = stamp x.c x.i ||| code xs := by
  by_cases h : active x.c x.i=true <;> simp [code,events,stamp,h,mask]

theorem cells_cons (x : Token) (xs : List Token) :
    cells B (x::xs) =
      if Token.selected B x then insert x.loc (cells B xs) else cells B xs := by
  by_cases h : Token.selected B x=true <;> simp [cells,h]

theorem mem_cells : (c,j) ∈ cells B xs ↔
    ∃ y ∈ xs, Token.selected B y=true ∧ y.c=c ∧ y.j=j := by
  simp only [cells,List.mem_toFinset,List.mem_map,List.mem_filter,Token.loc,Prod.mk.injEq,and_assoc]

@[simp] theorem bonus_cold (B : Board) (xs : List Token) (c j : Nat) :
    bonus B xs c j false=0 := by simp [bonus]

theorem bonus_none (no : (c,j) ∉ cells B xs) : bonus B xs c j hot = 0 := by
  simp [bonus,no]

theorem cell_update (B : Board) (hot : Bool) (stage : active x.c x.i → x.j=j) (xs : List Token) :
    let h := (B.pay x.c j).event x.i
    2*tally B (x::xs) + bonus B (x::xs) x.c j hot + (cells B xs).card =
    gain hot h + 2*tally B xs + bonus B xs x.c j (seenAfter hot h) + (cells B (x::xs)).card := by
  dsimp only
  have sel : Token.selected B x=true ↔ ((B.pay x.c j).event x.i).g=14 := by
    rw [B.centered]
    constructor
    · intro h
      rw [← stage (Token.relevant h)]
      exact of_decide_eq_true h
    · intro h
      have act : active x.c x.i=true := by
        unfold active
        apply decide_eq_true
        unfold Board.gate at h
        omega
      unfold Token.selected
      rw [stage act]
      exact decide_eq_true h
  by_cases yes : Token.selected B x=true
  · have pay := sel.mp yes
    have loc : x.loc=(x.c,j) := Prod.ext rfl (stage (Token.relevant yes))
    by_cases used : (x.c,j) ∈ cells B xs
    · cases hot <;> simp [bonus,cells_cons,yes,loc,used,insert_eq_of_mem used,gain,seenAfter,
        pay,tally] <;> omega
    · cases hot <;> simp [bonus,cells_cons,yes,loc,used,card_insert_of_notMem used,gain,seenAfter,
        pay,tally] <;> omega
  · have pay := mt sel.mpr yes
    have neg : (((B.pay x.c j).event x.i).g == 14) = false := beq_eq_false_iff_ne.mpr pay
    simp [bonus,cells_cons,yes,gain,seenAfter,pay,neg,tally]

end H30.Chip
