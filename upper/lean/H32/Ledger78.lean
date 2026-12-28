module
public import H32.Book78
@[expose] public section

/-! A bill can be applied in either orientation of the three legs.
No proof of its payment is built into the case selection. -/
namespace H30.Budget78
variable {k a b m e f n : Nat}

def Bill.permits (d : Bill) (e f : Nat) : Prop :=
  (d.p = 0 → e = 0) ∧ (d.q = 0 → f = 0)

instance (d : Bill) (e f : Nat) : Decidable (d.permits e f) := by
  unfold Bill.permits
  infer_instance

def Bill.cost (d : Bill) (e f : Nat) := d.n + (d.p-1)*e + (d.q-1)*f

def Bill.Paid (d : Bill) (k : Nat) : Prop :=
  ∀ e f, d.m + e + f ≤ 3 → d.permits e f → Limit k d.a d.b d.m e f (d.cost e f)

def Paid : Prop := ∀ k, ∀ d ∈ book k, d.Paid k

def Bill.test (d : Bill) (a b m e f n : Nat) : Nat :=
  if d.a=a ∧ d.b=b ∧ d.m=m ∧ d.permits e f then min n (d.cost e f) else n

def quote78 (a b m e f n : Nat) : List Bill → Nat
  | [] => n
  | d :: ds => d.test a b m e f (d.test b a m f e (quote78 a b m e f n ds))

def current (k a b m e f : Nat) := quote78 a b m e f (price k a b m e f) (book k)

theorem Bill.test_le {d : Bill} (z : d.Paid k) (lo : m+e+f ≤ 3) {score : Nat}
    (p : ∀ v, Limit k a b m e f v → score ≤ v) (h : score ≤ n) :
    score ≤ d.test a b m e f n := by
  unfold test
  split
  · rename_i hit
    obtain ⟨rfl,rfl,rfl,ok⟩ := hit
    exact le_min h (p _ (z e f lo ok))
  · exact h

theorem current_le (z : Paid) (lo : m+e+f ≤ 3) {score : Nat}
    (p : ∀ v, Limit k a b m e f v → score ≤ v)
    (q : ∀ v, Limit k b a m f e v → score ≤ v)
    (h : score ≤ price k a b m e f) : score ≤ current k a b m e f := by
  suffices ∀ l : List Bill, (∀ d ∈ l, d.Paid k) → score ≤ quote78 a b m e f (price k a b m e f) l from
    this (book k) (z k)
  intro l
  induction l with
  | nil => exact fun _ => h
  | cons d ds ih =>
    intro ok
    have w := ok d List.mem_cons_self
    exact Bill.test_le w lo p (Bill.test_le w (by omega) q
      (ih fun d hd => ok d (List.mem_cons_of_mem _ hd)))

def Case.left (q : Case) := current q.a q.c q.b q.m q.e q.f
def Case.mid (q : Case) := current q.b q.a q.c q.m q.g q.h
def Case.right (q : Case) := current q.c q.b q.a q.m q.i q.j

def Case.seven (q : Case) : Prop :=
  q.a=7 ∧ q.b=7 ∧ q.c=13 ∧ q.m=2 ∧ q.f=0 ∧ q.g=0 ∧ q.right ≤ 73

instance (q : Case) : Decidable q.seven := by unfold Case.seven; infer_instance

def Case.live (q : Case) : Bool :=
  decide (0 < q.a ∧ ¬q.seven ∧ q.need ≤ q.left + q.mid + q.right)

def after (m : Nat) := (kept m).filter Case.live

end H30.Budget78

namespace H30
open Budget78
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s}

namespace Frame78
variable (P : Frame78 13 A B C)
include P

theorem apply_prices78 (z : Paid) :
    win78 A B C ≤ current (B.home 13).card (A.home 13).card (C.home 13).card
      (spare 13 A B C).card (A.inside (B.home 13) 13) (C.inside (B.home 13) 13) := by
  have h := P.usage
  unfold used innerLow at h
  refine current_le z (by omega) (fun _ h => P.limit78 h) ?_ P.win_row78
  intro n pay
  rw [← win_rev78 C A B]
  apply P.rot.rot.dual.limit78
  rw [spare_dual,spare_rot 13 B C A,spare_rot 13 A B C]
  simpa only [Leg.rev_home,Leg.inside_rev] using pay

theorem prices78 (z : Paid) :
    win78 C A B ≤ (record78 A B C).left ∧ win78 A B C ≤ (record78 A B C).mid ∧
    win78 B C A ≤ (record78 A B C).right := by
  have a := P.rot.rot.apply_prices78 z
  have c := P.rot.apply_prices78 z
  rw [spare_rot 13 B C A,spare_rot 13 A B C] at a
  rw [spare_rot 13 A B C] at c
  exact ⟨a,P.apply_prices78 z,c⟩

theorem live78 (z : Paid) (l : (A.home 13).card ≤ (B.home 13).card)
    (r : (B.home 13).card ≤ (C.home 13).card) :
    record78 A B C ∈ after (spare 13 A B C).card := by
  obtain ⟨x,y,w⟩ := P.prices78 z
  apply List.mem_filter.mpr
  refine ⟨P.kept78 l r,decide_eq_true ?_⟩
  refine ⟨P.nonempty78,?_,P.need78.trans (Nat.add_le_add (Nat.add_le_add x y) w)⟩
  rintro ⟨a,b,c,m,f,g,t⟩
  exact P.rot.rot.seven78 (by rw [spare_rot 13 B C A,spare_rot 13 A B C]; exact m)
    c a b f g (w.trans t)

end Frame78

theorem Word.ledger78 (w : Sweep s) (n : s.card = 32) (ub : H32.Retain.Thirty α)
    (z : Paid) (high : 78 ≤ w.count (fun g => g=16)) :
    ∃ (T : Trim w) (D E F : Leg T.core), Frame78 13 D E F ∧
      (spare 13 D E F).card ≤ 3 ∧ record78 D E F ∈ after (spare 13 D E F).card ∧
      win78 F D E ≤ (record78 D E F).left ∧ win78 D E F ≤ (record78 D E F).mid ∧
      win78 E F D ≤ (record78 D E F).right := by
  obtain ⟨T,p⟩ := w.frame78 n ub high
  obtain ⟨D,E,F,q,l,r⟩ := p.sorted78
  exact ⟨T,D,E,F,q,q.few,q.live78 z l r,q.prices78 z⟩

end
end H30
