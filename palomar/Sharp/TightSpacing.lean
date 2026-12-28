module

public import Sharp.Common

@[expose] public section

/-! Equality in the spacing bound. At each time the central slots are locked
if the two occupants have already exchanged. The equality forces every
neighbor to release the lock and every step outside the band to preserve it. -/
namespace H30
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}


namespace Leg
variable (D : Leg s)

def tight := D.gate 14 = D.gate 13 + D.gate 15 + 1
def locked (t : Nat) := ∃ u x y, u < t ∧ D.step u x y ∧ D.rank t y = 13 ∧ D.rank t x = 14
def near (g : Nat) := g=13 ∨ g=15
def tick (g : Nat) := D.atom (fun _ _ i => i=g)
def neighbor (t : Nat) := D.tick 13 t + D.tick 15 t

theorem silent_slot (ht : t < D.len)
    (off : ∀ u v, D.step t u v → D.rank t v ≠ k ∧ D.rank t v ≠ k+1) (z : α) :
    D.rank (t+1) z = k ↔ D.rank t z = k := by
  by_cases h : ∃ u v, D.step t u v
  · obtain ⟨u,v,e⟩ := h
    have := off u v e
    have := D.exchange e
    by_cases a : z=u
    · subst z;omega
    by_cases b : z=v
    · subst z;omega
    rw [D.unchanged e a b]
  · rw [D.idle_rank ht h z]

theorem unlocked (e : D.step t x y) (g : D.rank t y = 14) : ¬D.locked t := by
  rintro ⟨u,v,w,lt,f,r,q⟩
  have := (D.exchange e).1
  have h := D.rank_inj t (D.domain f.2.1).2 (D.domain e.2.1).1 (by omega)
  have i := D.rank_inj t (D.domain f.2.1).1 (D.domain e.2.1).2 (by omega)
  change w=x at h
  change v=y at i
  subst v w
  exact D.asymm f.2.1 (D.before e lt.le)

theorem locks (e : D.step t x y) (g : D.rank t y = 14) : D.locked (t+1) := by
  have := D.exchange e
  exact ⟨t,x,y,by omega,e,by omega,by omega⟩

theorem tick_step (e : D.step t x y) (g : Nat) :
    D.tick g t = hit (D.rank t y = g) := D.atom_step e _

theorem tick_on {g : Nat} : D.tick g t = 1 ↔ ∃ x y, D.step t x y ∧ D.rank t y = g := hit_iff

theorem quiet_lock (ht : t < D.len) (off : ∀ x y, D.step t x y → ¬wide 12 (D.rank t y)) :
    D.locked t → D.locked (t+1) := by
  rintro ⟨u,x,y,lt,e,l,r⟩
  refine ⟨u,x,y,by omega,e,(D.silent_slot ht ?_ y).mpr l,(D.silent_slot ht ?_ x).mpr r⟩ <;>
    intro v w f <;> have := off v w f <;> unfold wide at this <;> omega

theorem step_spacing (ht : t < D.len) :
    hit (D.locked t) + D.tick 14 t ≤ hit (D.locked (t+1)) + D.neighbor t := by
  by_cases mid : D.tick 14 t = 1
  · obtain ⟨x,y,e,g⟩ := D.tick_on.mp mid
    rw [mid,hit_yes (D.locks e g),hit_no (D.unlocked e g)]
    omega
  have h : D.tick 14 t ≤ 1 := hit_le _
  have := hit_le (D.locked t)
  by_cases pos : 0 < D.neighbor t
  · omega
  have off : ∀ x y, D.step t x y → ¬wide 12 (D.rank t y) := by
    intro x y e g
    unfold wide at g
    have u : D.rank t y = 13 ∨ D.rank t y = 14 ∨ D.rank t y = 15 := by omega
    unfold neighbor at pos
    rcases u with q|q|q
    · have := D.tick_on.mpr ⟨x,y,e,q⟩; omega
    · exact mid (D.tick_on.mpr ⟨x,y,e,q⟩)
    · have := D.tick_on.mpr ⟨x,y,e,q⟩; omega
  have := hit_mono (D.quiet_lock ht off)
  omega

theorem spacing {a b : Nat} (ab : a ≤ b) (hi : b ≤ D.len) :
    hit (D.locked a) + span a b (D.tick 14) ≤ hit (D.locked b) + span a b D.neighbor :=
  span.separate (h:=fun t => hit (D.locked t)) ab (fun _ _ t => D.step_spacing (t.trans_le hi))

theorem tick_gate (i : Nat) : span 0 D.len (D.tick i) = D.gate i := rfl

theorem neighbor_total : span 0 D.len D.neighbor = D.gate 13 + D.gate 15 :=
  span.add (Nat.zero_le _) _ _

theorem lock_start : ¬D.locked 0 := by
  rintro ⟨_,_,_,lt,_⟩
  omega

theorem central_spacing : D.gate 14 ≤ D.gate 13 + D.gate 15 + 1 := by
  have h := D.spacing (Nat.zero_le D.len) le_rfl
  rw [D.neighbor_total,D.tick_gate] at h
  have := hit_le (D.locked D.len)
  omega

theorem lock_end (tight : D.tight) : D.locked D.len := by
  have h := D.spacing (Nat.zero_le D.len) le_rfl
  rw [D.neighbor_total,D.tick_gate] at h
  unfold Leg.tight at tight
  exact hit_pos.mp (by omega)

theorem tight_step (tight : D.tight) (ht : t < D.len) :
    hit (D.locked t) + D.tick 14 t = hit (D.locked (t+1)) + D.neighbor t := by
  apply le_antisymm (D.step_spacing ht)
  have left := D.spacing (Nat.zero_le t) ht.le
  have right := D.spacing (show t+1 ≤ D.len from ht) le_rfl
  have sum (f : Nat → Nat) : span 0 t f + f t + span (t+1) D.len f = span 0 D.len f := by
    rw [← span.succ (Nat.zero_le _),span.join (Nat.zero_le _) ht]
  have mid := sum (D.tick 14)
  have side := sum D.neighbor
  rw [D.tick_gate] at mid
  rw [D.neighbor_total] at side
  unfold Leg.tight at tight
  have := hit_le (D.locked D.len)
  omega

theorem tight_neighbor (tight : D.tight) (e : D.step t x y) (g : near (D.rank t y)) :
    D.locked t ∧ ¬D.locked (t+1) := by
  have a := D.tight_step tight e.1
  have := hit_le (D.locked t)
  unfold neighbor at a
  rw [D.tick_step e,D.tick_step e,D.tick_step e] at a
  have ne : D.rank t y ≠ 14 := by unfold near at g;omega
  rw [hit_no ne] at a
  rw [← hit_pos (P:=D.locked t),← hit_pos (P:=D.locked (t+1))]
  rcases g with h|h <;> rw [hit_yes h] at a <;> omega

theorem tight_quiet (tight : D.tight) (ht : t < D.len)
    (off : ∀ x y, D.step t x y → ¬wide 12 (D.rank t y)) :
    D.locked (t+1) ↔ D.locked t := by
  have s := D.tight_step tight ht
  have z (k : Nat) (p : wide 12 k) : D.tick k t = 0 := by
    apply hit_no
    rintro ⟨x,y,e,g⟩
    exact off x y e (g.symm ▸ p)
  unfold neighbor at s
  rw [z 14 (by unfold wide; decide),z 13 (by unfold wide; decide),z 15 (by unfold wide; decide)] at s
  rw [← hit_pos (P:=D.locked t),← hit_pos (P:=D.locked (t+1))]
  omega

@[simp] theorem tight_rev : D.rev.tight ↔ D.tight := by simp only [tight,D.gate_rev]

end Leg

theorem Scene.tight_bands (P : Scene 12 A B C)
    (h : total3 A B C 12 + A.volume 12 + B.volume 12 + C.volume 12 ≤ 144)
    (sat : 12+(spare 12 A B C).card+used 12 A B C=14) :
    A.volume 12 + B.volume 12 + C.volume 12 = 133 ∧ A.tight ∧ B.tight ∧ C.tight := by
  have := P.tight_low sat
  have many := P.many
  have mid := P.middle
  have := A.central_spacing
  have := B.central_spacing
  have := C.central_spacing
  unfold total3 at many mid
  simp only [Leg.volume,Leg.tight,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at h many mid ⊢
  omega

end
end H30
