module
public import H32.Token26
@[expose] public section

/-! Carry a sorted route across the checked grid. Only active hits
constrain the run number. Skipping a shift cannot duplicate a cell
because the remaining columns are ordered, and changing the run cannot
duplicate one by the active chronological order on its face. -/
namespace H30.Chip
open H30.Finite H30.Cert.Sparse H28.Finite.Rank
variable {B : Board} {G : Grid} {T c j w m : Nat} {hot : Bool}
variable {x : Token} {xs : List Token} {v u : List Nat}

structure Ahead (B : Board) (c j : Nat) (hot : Bool) (xs : List Token) : Prop where
  lo : B.a ≤ c
  hi : c ≤ B.stop
  bound : j ≤ B.last c
  terminal : c=B.stop → j=0 ∧ hot=false
  fit : ∀ x ∈ xs, Token.valid B x
  sorted : xs.Pairwise Token.order
  later : ∀ x ∈ xs, c≤x.c ∧ (active x.c x.i → second c=second x.c → j≤x.j)

namespace Ahead
theorem next_col (a : Ahead B c j hot xs) (lt : c<B.stop) (past : ∀ x ∈ xs, c<x.c) :
    Ahead B (c+1) (B.afterCol c j) false xs := by
  have := a.lo
  have z := a.bound
  refine ⟨by omega,by omega,?_,?_,a.fit,a.sorted,?_⟩
  · unfold Board.afterCol
    split
    · exact Nat.zero_le _
    · unfold Board.last at z ⊢
      split <;> split at z <;> omega
  · intro endcol
    simp [Board.afterCol,endcol]
  · intro y hy
    refine ⟨past y hy,?_⟩
    intro act side
    unfold Board.afterCol
    split
    · exact Nat.zero_le _
    · apply (a.later y hy).2 act
      rw [←side]
      by_cases pos : 15 < c
      · simp [second,pos,show 15<c+1 by omega]
      · simp [second,pos,show ¬15<c+1 by omega]

theorem next_run (a : Ahead B c j hot (x::xs)) (lt : c<B.stop) (eq : x.c=c)
    (hotx : active x.c x.i) (later : j<x.j) : Ahead B c (j+1) false (x::xs) := by
  have z := (a.fit x List.mem_cons_self).2.2 hotx
  rw [eq] at z
  refine ⟨a.lo,a.hi,by omega,fun endcol => (by omega),a.fit,a.sorted,?_⟩
  intro y hy
  refine ⟨(a.later y hy).1,?_⟩
  intro act side
  rcases List.mem_cons.mp hy with rfl|mem
  · exact later
  · have := (List.pairwise_cons.mp a.sorted).1 y mem
    exact le_trans later (this.2 hotx act (by rw [eq,side]))

theorem no_cell (a : Ahead B c (j+1) false xs) : (c,j) ∉ cells B xs := by
  intro h
  obtain ⟨y,hy,act,eq,rfl⟩ := mem_cells.mp h
  have := (a.later y hy).2 (Token.relevant act) (by rw [eq])
  omega

theorem head (a : Ahead B c j hot (x::xs)) (here : ¬∀ y ∈ x::xs, c<y.c) : x.c=c := by
  have := (a.later x List.mem_cons_self).1
  by_contra ne
  apply here
  intro y hy
  rcases List.mem_cons.mp hy with rfl|mem
  · omega
  · have := ((List.pairwise_cons.mp a.sorted).1 y mem).1
    omega
end Ahead

set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 2000000 in
theorem follow26 {B : Board} {G : Grid} {T c j w m : Nat} {hot : Bool}
    {xs : List Token} {v u : List Nat} (ok : complete B T G=true) (p : Path v xs u)
    (a : Ahead B c j hot xs) (len : v.length=B.k)
    (state : Safe T (G c j) (rank v) hot w m) :
    ∃ z, w + 2*tally B xs + bonus B xs c j hot ≤ z + (cells B xs).card ∧
       Safe T (G B.stop 0) (rank u) false z (m ||| code xs) := by
  rcases a.hi.eq_or_lt with eq|lt
  · obtain ⟨rfl,rfl⟩ := a.terminal eq
    have no : xs=[] := by
      cases xs with
      | nil => rfl
      | cons x xs =>
        have := (a.later x List.mem_cons_self).1
        have := (a.fit x List.mem_cons_self).2.1
        omega
    subst xs
    cases p
    rw [eq] at state
    exact ⟨w,by simp [tally],by simpa [code,events,mask] using state⟩
  have hr : rank v < fact B.k := len ▸ rank_lt v
  have step := extract ok a.lo lt a.bound
  by_cases past : ∀ y ∈ xs, c<y.c
  · have none : (c,j) ∉ cells B xs := by
      intro h
      obtain ⟨y,hy,_,same,_⟩ := mem_cells.mp h
      have := past y hy
      omega
    obtain ⟨z,h,st⟩ := follow26 ok p (a.next_col lt past) len (next step hr state)
    rw [bonus_cold] at h
    exact ⟨z,by rwa [bonus_none none],st⟩
  cases p with
  | done => simp at past
  | @step v v' u x xs asc rest =>
    have eq := a.head past
    by_cases go : active x.c x.i → x.j=j
    · have more : Ahead B x.c j (seenAfter hot ((B.pay x.c j).event x.i)) xs := by
        rw [eq]
        refine ⟨a.lo,a.hi,a.bound,fun endcol => (by omega),?_,(List.pairwise_cons.mp a.sorted).2,?_⟩
        · exact fun y hy => a.fit y (List.mem_cons_of_mem _ hy)
        · exact fun y hy => a.later y (List.mem_cons_of_mem _ hy)
      have step' : check B T G x.c j=true := eq.symm ▸ step
      have init : Safe T (G x.c j) (rank v) hot w m := eq.symm ▸ state
      obtain ⟨z,h,st⟩ := follow26 ok rest more (asc.perm.length_eq.symm.trans len)
        (take step' asc len init)
      refine ⟨z,?_,?_⟩
      · have := cell_update B hot go xs
        rw [← eq]
        omega
      · rw [code_cons,← Nat.or_assoc]
        exact st
    · have act : active x.c x.i=true := by by_contra no;exact go fun y => (no y).elim
      have g := (a.later x List.mem_cons_self).2 act (by rw [eq])
      have h : j<x.j := by omega
      have more := a.next_run lt eq act h
      have k := (a.fit x List.mem_cons_self).2.2 act
      rw [eq] at k
      have new := turn step (show j<B.last c by omega) hr state
      obtain ⟨z,d,st⟩ := follow26 ok (.step asc rest) more len new
      rw [bonus_cold] at d
      exact ⟨z,by rwa [bonus_none more.no_cell],st⟩
termination_by (xs.length,B.stop-c,B.last c-j)
decreasing_by
  all_goals simp_wf
  all_goals try subst_vars
  all_goals first
    | apply Prod.Lex.left; simp only [List.length_cons]; omega
    | apply Prod.Lex.right; apply Prod.Lex.left; omega
    | apply Prod.Lex.right; apply Prod.Lex.right; omega

theorem Certified.sound {bands : List Band} {v m : Nat}
    (book : Certified B T bands) (ordered : B.a < B.stop) (p : Covers B v m) :
    ∃ z, v ≤ z ∧ Result T bands z m := by
  obtain ⟨G,complete,start,stop⟩ := book
  obtain ⟨xs,R,score,rfl⟩ := p
  have init : Ahead B B.a 0 false xs :=
    ⟨le_rfl,ordered.le,Nat.zero_le _,by simp,R.fit,R.order,
      fun x hx => ⟨(R.fit x hx).1,fun _ _ => Nat.zero_le _⟩⟩
  obtain ⟨z,h,st⟩ := follow26 complete R.path init List.length_range (initial start)
  rw [Nat.zero_or] at st
  exact ⟨z,by omega,finish stop st⟩

end H30.Chip
