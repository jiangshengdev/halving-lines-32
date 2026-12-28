module
public import H32.Retain
@[expose] public section

/-!
A three-pole selection carrying an additional constraint on every arc.
For any 32-label counterexample above 72, the selection has positive
first interval. No assumption about simultaneous pole events is required.
-/
namespace H32.Retain
open H30 Finset
noncomputable section
open scoped Classical

variable {α : Type} {s : Finset α} {w : Sweep s}

/-- In the first arc of a valid triple, the pole on the left never occupies
the last slot of the left half. The two endpoint comparisons are with the
first pole at x and the second pole at y+1. -/
theorem interior {f : Motion α} (n : f.N = 32)
    (inj : ∀ t a b, f.active a → f.active b → f.pos t a = f.pos t b → a = b)
    {p q r : α} {x y z u : Nat} (hp : f.Mark p x) (hq : f.Mark q (y+f.L))
    (hr : f.Mark r z) (pr : p ≠ r) (qr : q ≠ r)
    (yz : y < z) (zx : z < x+f.L) (lo : x < u) (hi : u ≤ y) : f.pos u r ≤ 14 := by
  have first := f.before hr zx (show x ≤ z by omega)
  have last := f.before hr (show z < y+1+f.L by omega) (show y+1 ≤ z by omega)
  have a := hp.2.1
  have b := hq.2.2.1
  rw [show y+f.L+1 = y+1+f.L by omega] at b
  have qy := f.mirror q hq.1 (y+1)
  have left : f.pos x p ≠ f.pos x r := fun e => pr (inj x p r hp.1 hr.1 e)
  have right : f.pos (y+1) q ≠ f.pos (y+1) r := fun e => qr (inj _ q r hq.1 hr.1 e)
  obtain ⟨h,_,_,s0,l0,r0,h0⟩ := hr
  by_cases cmp : s0 ≤ u
  · have := f.sweep r h s0 h0 u (y+1) cmp (by omega) (by omega)
    omega
  · have := f.sweep r h s0 h0 (x+f.L) (u+f.L) (by omega) (by omega) (by omega)
    have := f.mirror r h x
    have := f.mirror r h u
    omega

def Gap (T : Trim w) (i j : Nat) : Prop :=
  span i j (T.inner.gate 14) + T.inner.gates T.W 15 + 1 ≤
    70 + span i j (T.inner.gate 15)

def AllGaps (T : Trim w) : Prop :=
  Gap T T.W.a T.W.b ∧ Gap T (T.W.b+w.L) (T.W.c+w.L) ∧ Gap T T.W.c (T.W.a+w.L)

/-- The exact type of the previously proved theorem H30.word_upper70,
specialized to the ambient label type. -/
def Thirty (α : Type) : Prop :=
  ∀ {u : Finset α} (v : Sweep u), u.card = 30 → v.count (fun g => g=15) ≤ 70

theorem one (T : Trim w) (n : s.card = 32) (ub : Thirty α) (P : Pole T)
    {i j k l o p : Nat} (ij : i ≤ j) (kl : k ≤ l) (op : o ≤ p)
    (parts : ∀ h, T.W.sum h = span i j h + span k l h + span o p h)
    (ci : ∀ t, i ≤ t → t < j → T.W.covers t ∧ w.rank (t+1) P.z ≤ 14)
    (ck : ∀ t, k ≤ t → t < l → T.W.covers t ∧ 16 ≤ w.rank (t+1) P.z)
    (co : ∀ t, o ≤ t → t < p → T.W.covers t ∧ 16 ≤ w.rank (t+1) P.z) :
    Gap T i j := by
  have h : T.W.sum P.free + 1 ≤ 70 := (P.freeTotal n).trans_le (ub P.v (P.size n))
  rw [parts] at h
  have hi : span i j (T.inner.gate 14) ≤ span i j P.free :=
    span.mono ij fun t a b => P.bound n (ci t a b).1 _ (.inl ⟨rfl,(ci t a b).2⟩)
  have hk : span k l (T.inner.gate 15) ≤ span k l P.free :=
    span.mono kl fun t a b => P.bound n (ck t a b).1 _ (.inr ⟨rfl,(ck t a b).2⟩)
  have ho : span o p (T.inner.gate 15) ≤ span o p P.free :=
    span.mono op fun t a b => P.bound n (co t a b).1 _ (.inr ⟨rfl,(co t a b).2⟩)
  change span i j (T.inner.gate 14) + T.W.sum (T.inner.gate 15) + 1 ≤ 70 + span i j (T.inner.gate 15)
  rw [parts]
  omega

variable (w) (n : s.card = 32)
def pick (D : (w.motion (by omega)).Cuts) : Trim w := by
  let W : Window w.L := ⟨D.a,D.b,D.c,D.ab,D.bc.le,D.ca.le⟩
  have first {x : α} {t : Nat} (h : (w.motion (by omega)).Mark x t) :
      ∃ u, w.rank u x = 0 := by
    obtain ⟨u,_,_,e⟩ := h.2.2.2
    exact ⟨u,e⟩
  refine ⟨W,D.p,D.q,D.r,D.hp.1,D.hq.1,D.hr.1,D.different,
    first D.hp,first D.hq,first D.hr,?_⟩
  intro t h
  change D.a ≤ t ∧ t < D.b ∨ D.b+w.L ≤ t ∧ t < D.c+w.L ∨ D.c ≤ t ∧ t < D.a+w.L at h
  rcases h with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact .inr (.inr (D.first_arc l r))
  · have eq : t = t-w.L+w.L := by omega
    rw [eq]
    exact .inl (D.second_arc (t:=t-w.L) (by omega) (by omega))
  · exact .inr (.inl (D.third_arc l r))

include n in
theorem select (ub : Thirty α) (high : 73 ≤ w.count (fun g => g=16)) :
    ∃ T : Trim w, AllGaps T := by
  let f := w.motion (by omega)
  obtain ⟨D⟩ := f.cuts_exist
  have nf : f.N = 32 := n
  have inj : ∀ t a b, f.active a → f.active b → f.pos t a = f.pos t b → a=b :=
    fun t _ _ ha hb h => w.rank_inj t ha hb h
  let T := pick w n D
  have ab := D.ab
  have bc := D.bc
  have ca := D.ca
  have L : f.L = w.L := rfl
  have second (t : Nat) (l : D.b+f.L ≤ t) (r : t < D.c+f.L) :
      16 ≤ w.rank (t+1) D.q ∧ 16 ≤ w.rank (t+1) D.r := by
    have k := (D.second_arc (t:=t-f.L) (by omega) (by omega)).2
    rw [nf,Nat.sub_add_cancel (show f.L ≤ t by omega)] at k
    exact k
  have left (t : Nat) (l : D.a ≤ t) (r : t < D.b) :
      16 ≤ w.rank (t+1) D.p ∧ 16 ≤ w.rank (t+1) D.q := by
    have k := D.first_arc l r
    rw [nf] at k
    exact ⟨k.1,k.2.1⟩
  have right (t : Nat) (l : D.c ≤ t) (r : t < D.a+f.L) :
      16 ≤ w.rank (t+1) D.p ∧ 16 ≤ w.rank (t+1) D.r := by
    have k := D.third_arc l r
    rw [nf] at k
    exact ⟨k.1,k.2.2⟩
  let R : Pole T := ⟨T.r,T.hr,fun h => (T.mem.mp h).1 rfl,T.fr⟩
  have ga : Gap T D.a D.b := by
    refine one T n ub R ab (Nat.add_le_add_right bc.le f.L) ca.le (fun _ => rfl) ?_ ?_ ?_
    · exact fun t l r => ⟨.inl ⟨l,r⟩,interior nf inj D.hp D.hq D.hr
        D.different.2.1 D.different.2.2 bc ca (by omega) r⟩
    · exact fun t l r => ⟨.inr (.inl ⟨l,r⟩),(second t l r).2⟩
    · exact fun t l r => ⟨.inr (.inr ⟨l,r⟩),(right t l r).2⟩
  have strict : D.a < D.b := by
    by_contra! notlt
    have e := T.central (m:=16) n (by decide)
    change w.count (fun g => g=16) = _ + T.inner.gates T.W 15 ∧ _ at e
    unfold Gap at ga
    rw [show D.a = D.b by omega,span.same,span.same] at ga
    omega
  refine ⟨T,ga,?_,?_⟩
  · change Gap T (D.b+f.L) (D.c+f.L)
    let P : Pole T := ⟨T.p,T.hp,fun h => (T.mem.mp h).2.2.1 rfl,T.fp⟩
    refine one T n ub P (Nat.add_le_add_right bc.le f.L) ca.le ab ?_ ?_ ?_ ?_
    · intro h
      change span D.a D.b h + span (D.b+f.L) (D.c+f.L) h + span D.c (D.a+f.L) h = _
      omega
    · exact fun t l r => ⟨.inr (.inl ⟨l,r⟩),interior nf inj D.hq (f.repeat_mark D.hr)
        (f.repeat_mark D.hp) D.different.1.symm D.different.2.1.symm
        (by omega) (by omega) (by omega) r⟩
    · exact fun t l r => ⟨.inr (.inr ⟨l,r⟩),(right t l r).1⟩
    · exact fun t l r => ⟨.inl ⟨l,r⟩,(left t l r).1⟩
  · change Gap T D.c (D.a+f.L)
    let Q : Pole T := ⟨T.q,T.hq,fun h => (T.mem.mp h).2.1 rfl,T.fq⟩
    refine one T n ub Q ca.le ab (Nat.add_le_add_right bc.le f.L) ?_ ?_ ?_ ?_
    · intro h
      change span D.a D.b h + span (D.b+f.L) (D.c+f.L) h + span D.c (D.a+f.L) h = _
      omega
    · exact fun t l r => ⟨.inr (.inr ⟨l,r⟩),interior nf inj D.hr (f.repeat_mark D.hp)
        D.hq D.different.2.2.symm D.different.1 (by omega) (by omega) (by omega) r⟩
    · exact fun t l r => ⟨.inl ⟨l,r⟩,(left t l r).2⟩
    · exact fun t l r => ⟨.inr (.inl ⟨l,r⟩),(second t l r).1⟩

end
end H32.Retain
