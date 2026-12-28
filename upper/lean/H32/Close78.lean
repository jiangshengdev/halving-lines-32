module
public import H32.Selected78
public import H32.DryScene78
@[expose] public section

/-! Explicit outstanding local obligations after selection. Neither a result
on a 32-point set nor a bound on a 32-label sweep is an input. -/
namespace H30
open Budget78 H30.Finite
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

def DryClosed78 : Prop :=
  (∀ {xs ys zs : List Hit}, DryCycle78 9 9 11 xs ys zs → False) ∧
  (∀ {xs ys zs : List Hit}, DryCycle78 9 10 10 xs ys zs → False)

def FreeClosed78 (α : Type) : Prop :=
  ∀ {u : Finset α} {D E F : Leg u}, Frame78 13 D E F →
    (record78 D E F).residual ∈ listed (spare 13 D E F).card →
    1 ≤ (spare 13 D E F).card → (spare 13 D E F).card + used 13 D E F = 3 →
    win78 F D E ≤ (record78 D E F).left →
    win78 D E F ≤ (record78 D E F).mid →
    win78 E F D ≤ (record78 D E F).right → False

theorem Frame78.no_dry78 (P : Frame78 13 A B C) (dry : DryClosed78)
    (sel : (record78 A B C).balanced = true) : False := by
  simp only [Case.balanced,decide_eq_true_eq] at sel
  obtain ⟨m,a,other⟩ := sel
  change (spare 13 A B C).card=0 at m
  change (A.home 13).card=9 at a
  rcases other with ⟨b,c,_⟩|⟨b,c,_⟩
  · change (B.home 13).card=9 at b
    change (C.home 13).card=11 at c
    obtain ⟨x,y,z,q⟩ := P.dry_cycle78 m (by omega) (by omega) (by omega)
    rw [a,b,c] at q
    exact dry.1 q
  · change (B.home 13).card=10 at b
    change (C.home 13).card=10 at c
    obtain ⟨x,y,z,q⟩ := P.dry_cycle78 m (by omega) (by omega) (by omega)
    rw [a,b,c] at q
    exact dry.2 q

theorem Word.upper77_of_local (ub : H32.Retain.Thirty α)
    (z : Paid) (dry : DryClosed78) (free : FreeClosed78 α)
    (w : Sweep s) (n : s.card = 32) : w.count (fun g => g=16) ≤ 77 := by
  by_contra! high
  obtain ⟨T,A,B,C,P,sel,l,m,r⟩ := w.selection78 n ub z high
  rcases sel with h|⟨d,k,t⟩
  · exact P.no_dry78 dry h
  · exact free P d k t l m r

end
end H30
