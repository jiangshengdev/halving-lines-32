module

public import Sharp.WingModel

@[expose] public section

/-! A forward view of strict column rhythm, including empty columns. -/
namespace H30.Wing
open H30.Finite H28.Finite.Rank
variable {k a b c d i j q t p x y : Nat} {v w l r X Y : List Nat} {strict : Bool}

variable {hs : List Hit} {q' : Nat}

inductive Pending : Nat → List Nat → Prop
  | done {s} (h : s ≠ 2) : Pending s []
  | center {s l} (h : s ≠ 1) (tail : Pending 1 l) : Pending s (14::l)
  | edge {g l} (h : Leg.near g) (tail : Pending 2 l) : Pending 1 (g::l)

theorem pending_append (h : Rhythm l q) (next : Pending q r) :
    Pending 0 (l ++ r) := by
  induction h generalizing r with
  | nil => exact next
  | center _ n ih =>
    rw [List.append_assoc]
    exact ih (Pending.center n next)
  | side _ n ih =>
    rw [List.append_assoc]
    exact ih (Pending.edge n next)

theorem pending_start (h : l = [] ∨ Rhythm l 1) : Pending 0 l := by
  rcases h with rfl|h
  · exact .done (by decide)
  · simpa using pending_append h (.done (by decide))

def trace (d : Nat) (hs : List Hit) := bandColumn d (faceScript false hs)
def stamp (d i : Nat) : Hit := ⟨false,d+i,i⟩

theorem trace_head (t d i : Nat) (hs : List Hit) :
    trace t (stamp d i::hs) =
    if 13 ≤ d+i ∧ d+i ≤ 15 ∧ d=t then (d+i)::trace t hs else trace t hs := by
  by_cases h : 13 ≤ d+i ∧ d+i ≤ 15
  · have yes : (stamp d i).three = true := decide_eq_true h
    simp only [trace,faceScript,List.filter_cons,yes,ite_true]
    by_cases z : d=t
    · subst t; simp [stamp,h.1,h.2,bandColumn]
    · simp [stamp,z,h.1,h.2,bandColumn]
  · have no : (stamp d i).three = false := decide_eq_false h
    rw [ite_eq_right (fun p => h ⟨p.1,p.2.1⟩)]
    simp only [trace,faceScript,List.filter_cons,no,Bool.false_eq_true,ite_false]

theorem trace_nil (d : Nat) : trace d [] = [] := rfl

theorem trace_blank (high : ∀ h ∈ hs, d < h.g-h.i) : trace d hs = [] := by
  unfold trace bandColumn
  have f : (faceScript false hs).filter (fun p => p.1-p.2==d) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    obtain ⟨h,m,rfl⟩ := List.mem_map.mp hp
    have b := high h (List.mem_filter.mp (List.mem_filter.mp m).1).1
    exact fun a => (Nat.ne_of_lt b) (eq_of_beq a).symm
  rw [f];rfl

def beat (strict : Bool) (d i q q' : Nat) : Prop :=
  if strict = true ∧ d < 12 ∧ 13 ≤ d+i ∧ d+i ≤ 15 then
    if d+i=14 then q ≠ 1 ∧ q'=1 else q=1 ∧ q'=2
  else q'=q

theorem beat.suffix (h : beat strict d i q q') (hi : 12-d < i) :
    stepOK strict (12-d) (i-(12-d)) q q' := by
  unfold beat at h
  unfold stepOK
  cases strict
  · simpa using h
  · simp only [true_and] at h ⊢
    split at h <;> split <;> first | omega | (split at h <;> split <;> omega)

theorem beat.quiet (h : beat strict d i q q') (lo : i < 12-d) : q' = q := by
  unfold beat at h
  split at h <;> omega

/-- Look at the current column's pending script, and retain every later
column's initial script. Untested columns always carry phase zero. -/
structure Control (strict : Bool) (d q : Nat) (hs : List Hit) : Prop where
  now : if strict = true ∧ d < 12 then Pending q (trace d hs) else q = 0
  future : ∀ t, d < t → strict = true → t < 12 → Pending 0 (trace t hs)

namespace Control
variable (H : Control strict d q hs)
include H

theorem end_state (done : trace d hs = []) : q ≠ 2 := by
  have h := H.now
  rw [done] at h
  split at h
  · cases h with | done n => exact n
  · omega

theorem central (hi : 12 ≤ d) : q = 0 :=
  by simpa only [ite_eq_right (show ¬(strict = true ∧ d<12) from by omega)] using H.now

theorem skip : Control strict (d+1) 0 hs := by
  refine ⟨?_,fun t h => H.future t (by omega)⟩
  split
  · rename_i y
    exact H.future _ (by omega) y.1 y.2
  · rfl

omit H in
theorem move (h : Control strict d q (stamp d i::hs)) :
    ∃ q', beat strict d i q q' ∧ Control strict d q' hs := by
  have fut (t : Nat) (ht : d<t) (st : strict=true) (hi : t<12) : Pending 0 (trace t hs) := by
    have p := h.future t ht st hi
    rw [trace_head,ite_eq_right (fun e => (Nat.ne_of_lt ht) e.2.2)] at p
    exact p
  have now := h.now
  by_cases act : strict=true ∧ d<12
  · rw [ite_eq_left act,trace_head] at now
    by_cases good : 13 ≤ d+i ∧ d+i ≤ 15
    · rw [ite_eq_left ⟨good.1,good.2,rfl⟩] at now
      have on : strict=true ∧ d<12 ∧ 13 ≤ d+i ∧ d+i ≤ 15 := ⟨act.1,act.2,good⟩
      by_cases cen : d+i=14
      · rw [cen] at now
        cases now with
        | center ne t => exact ⟨1,by rw [beat,ite_eq_left on,ite_eq_left cen];exact ⟨ne,rfl⟩,
            ⟨by rw [ite_eq_left act];exact t,fut⟩⟩
        | edge h _ => simp [Leg.near] at h
      · generalize g : d+i=n at now
        cases now with
        | center _ _ => omega
        | edge _ t => exact ⟨2,by rw [beat,ite_eq_left on,ite_eq_right cen];exact ⟨rfl,rfl⟩,
            ⟨by rw [ite_eq_left act];exact t,fut⟩⟩
    · rw [ite_eq_right (fun e => good ⟨e.1,e.2.1⟩)] at now
      exact ⟨q,by rw [beat,ite_eq_right (fun e => good e.2.2)],⟨by rw [ite_eq_left act];exact now,fut⟩⟩
  · rw [ite_eq_right act] at now
    exact ⟨q,by rw [beat,ite_eq_right (fun e => act ⟨e.1,e.2.1⟩)],⟨by rw [ite_eq_right act];exact now,fut⟩⟩

end Control

end H30.Wing
