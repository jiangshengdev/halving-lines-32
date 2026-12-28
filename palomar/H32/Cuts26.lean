module
public import H32.Plan26
@[expose] public section

/-! Build the second deletion together with its actual marks. Pull the
first window's count back to three run schedules on the 26-label sweep. -/
namespace H30
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {w : Sweep s}

structure Task26 (A B C : Leg s) (X Y Z : Plan26) : Prop extends Layer26 11 A B C where
  empty : (spare 11 A B C).card = 0
  switches : X.r+Y.r+Z.r ≤ 3
  positive : X.pos+Y.pos+Z.pos ≤ 3
  high : 69 + X.r+Y.r+Z.r ≤ A.score26 X + B.score26 Y + C.score26 Z

theorem Task26.rot {A B C : Leg s} {X Y Z : Plan26} (P : Task26 A B C X Y Z) :
    Task26 B C A Y Z X := by
  obtain ⟨k,empty,turns,plus,high⟩ := P
  exact ⟨k.rot,by rw [spare_rot];exact empty,by omega,by omega,by omega⟩

namespace Word
variable {size : 5 ≤ s.card}

def poles26 (D : (w.motion size).Cuts) : Trim w := by
  let W : Window w.L := ⟨D.a,D.b,D.c,D.ab,D.bc.le,D.ca.le⟩
  have first {x : α} {t : Nat} (h : (w.motion size).Mark x t) : ∃ u, w.rank u x = 0 := by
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

theorem plans26 (D : (w.motion size).Cuts) (W : Window w.L) (n : s.card=29)
    (high : 75 ≤ w.gates W 15) :
    let T := poles26 D
    let U := T.W
    ∃ X Y Z : Plan26, X.r+Y.r+Z.r ≤ 3 ∧ X.pos+Y.pos+Z.pos ≤ 3 ∧
      69+X.r+Y.r+Z.r ≤ (T.inner.leg₀ U).score26 X + (T.inner.leg₁ U).score26 Y +
        (T.inner.leg₂ U).score26 Z := by
  let T := poles26 D
  let U := T.W
  have ab : U.a ≤ U.b := D.ab
  have bc : U.b < U.c := D.bc
  have ca : U.c < U.a+w.L := D.ca
  have P : (w.motion size).Mark T.p U.a := D.hp
  have Q : (w.motion size).Mark T.q (U.b+w.L) := D.hq
  have R : (w.motion size).Mark T.r U.c := D.hr
  obtain ⟨x,hx⟩ := w.start26 W n size P Q T.diff.1 ab (by omega)
  obtain ⟨y,hy⟩ := w.start26 W (b:=U.c+w.L) n size Q ((w.motion size).repeat_mark R)
    T.diff.2.2 (by omega) (by omega)
  obtain ⟨z,hz⟩ := w.start26 W (b:=U.a+w.L) n size R ((w.motion size).repeat_mark P)
    T.diff.2.1.symm ca.le (by omega)
  have dx : T.p ∉ T.core := fun h => (T.mem.mp h).2.2.1 rfl
  have dy : T.q ∉ T.core := fun h => (T.mem.mp h).2.1 rfl
  have dz : T.r ∉ T.core := fun h => (T.mem.mp h).1 rfl
  let X := W.plan26 U.a U.b x
  let Y := W.plan26 (U.b+w.L) (U.c+w.L) y
  let Z := W.plan26 U.c (U.a+w.L) z
  have arcs := W.plan26_total U w.length hx.left.le hx.right hy.left.le hy.right hz.left.le hz.right
  refine ⟨X,Y,Z,arcs.2,arcs.1,?_⟩
  have sum : T.W.sum (w.keep26 T.core W) ≤ (T.inner.leg₀ U).score26 X +
       (T.inner.leg₁ U).score26 Y + (T.inner.leg₂ U).score26 Z :=
    Nat.add_le_add (Nat.add_le_add
      (T.on_leg26 W n (T.inner.leg₀ U) rfl rfl dx (fun _ l r => .inl ⟨l,r⟩) hx)
      (T.on_leg26 W n (T.inner.leg₁ U) rfl rfl dy (fun _ l r => .inr (.inl ⟨l,r⟩)) hy))
      (T.on_leg26 W n (T.inner.leg₂ U) rfl rfl dz (fun _ l r => .inr (.inr ⟨l,r⟩)) hz)
  have price : w.charge26 W T.p + w.charge26 W T.q + w.charge26 W T.r +
      X.r + Y.r + Z.r ≤ 6 := by
    have := hx.paid
    have := hy.paid
    have := hz.paid
    have := W.clock_mono hx.right
    have yb : y ≤ U.c+w.L := hy.right
    have za : z ≤ U.a+w.L := hz.right
    have := W.clock_mono yb
    have := W.clock_mono za
    have := W.clock_shift w.length U.a
    have := W.clock_shift w.length U.b
    have := W.clock_shift w.length U.c
    simp only [X,Y,Z,Window.plan26]
    omega
  have bound := T.cover26 W n
  change 69+X.r+Y.r+Z.r ≤ (T.inner.leg₀ U).score26 X + (T.inner.leg₁ U).score26 Y +
    (T.inner.leg₂ U).score26 Z
  omega

theorem task26 (w : Sweep s) (W : Window w.L) (n : s.card=29) (q : w.shallow 11 ≤ 246)
    (high : 75 ≤ w.gates W 15) :
    ∃ (T : Trim w) (A B C : Leg T.core) (X Y Z : Plan26),
      Task26 A B C X Y Z ∧ good26 (A.home 11).card (B.home 11).card (C.home 11).card := by
  obtain ⟨D⟩ := (w.motion (by omega)).cuts_exist
  let T := poles26 D
  obtain ⟨K,e,_,shape,_⟩ := T.shape26 n q
  obtain ⟨X,Y,Z,c,p,h⟩ := plans26 D W n high
  have task : Task26 (T.inner.leg₀ T.W) (T.inner.leg₁ T.W) (T.inner.leg₂ T.W) X Y Z :=
    ⟨K,e,c,p,h⟩
  rcases shape with a|b|c
  · exact ⟨T,_,_,_,X,Y,Z,task,a⟩
  · exact ⟨T,_,_,_,Y,Z,X,task.rot,b⟩
  · exact ⟨T,_,_,_,Z,X,Y,task.rot.rot,c⟩

end Word
end
end H30
