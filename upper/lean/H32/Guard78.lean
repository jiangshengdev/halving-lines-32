module
public import H32.FrameBudget
@[expose] public section

/-! A gap between two different central cells must contain a mixed
neighbor. Each mixed center counts as a separate cell. All statements
here also allow one or both active sets to be empty. -/
namespace H30.Leg
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} (D : Leg s)
variable {U V : Finset α} {x y p q : α} {t k : Nat}

def core78 (U : Finset α) (t : Nat) : Prop :=
  ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U ∧ D.rank t y = 15

def seen78 (U : Finset α) (t : Nat) : Finset Nat :=
  ((range t).filter (D.core78 U)).image (D.front U 15)

theorem core78_of_step (e : D.step t x y) (U : Finset α) :
    D.core78 U t ↔ x ∈ U ∧ y ∈ U ∧ D.rank t y = 15 := by
  refine ⟨?_,fun h => ⟨x,y,e,h⟩⟩
  rintro ⟨a,b,h,u⟩
  obtain ⟨rfl,rfl⟩ := D.single e h
  exact u

theorem seen78_succ (U : Finset α) (t : Nat) :
    D.seen78 U (t+1) =
    if D.core78 U t then insert (D.front U 15 t) (D.seen78 U t) else D.seen78 U t := by
  unfold seen78
  rw [range_add_one,filter_insert]
  split <;> simp only [image_insert]

theorem seen78_final (sub : U ⊆ s) (k : Nat) :
    k ∈ D.seen78 U D.len ↔ D.cell U 15 k := by
  simp only [seen78,mem_image,mem_filter,mem_range,core78]
  constructor
  · rintro ⟨t,⟨_,x,y,e,hx,hy,g⟩,eq⟩
    exact ⟨t,x,y,e,hx,hy,g,by rw [D.prior_eq sub (sub hy),g,eq]⟩
  · rintro ⟨t,x,y,e,hx,hy,g,eq⟩
    rw [D.prior_eq sub (sub hy),g] at eq
    exact ⟨t,⟨e.1,x,y,e,hx,hy,g⟩,eq⟩

def guard78 (U V : Finset α) (t : Nat) : Prop :=
  ∃ p q, p ∈ s ∧ q ∈ s ∧ D.rank t p = 14 ∧ D.rank t q = 15 ∧
  ((p ∉ U ∧ q ∈ U) ∨ (p ∈ V ∧ q ∉ V) ∨
   (p ∈ U ∧ q ∈ U ∧ D.front U 15 t ∈ D.seen78 U t) ∨
   (p ∈ V ∧ q ∈ V ∧ D.front V 15 t ∈ D.seen78 V t) ∨
   (p ∉ U ∧ p ∉ V ∧ q ∉ U ∧ q ∉ V ∧ ∃ i, i < t ∧ D.step i q p))

def mix78 (U V : Finset α) (x y : α) : Prop :=
  ¬(x ∈ U ∧ y ∈ U) ∧ ¬(x ∈ V ∧ y ∈ V)

def mid78 (U V : Finset α) (x y : α) (g : Nat) : Prop := mix78 U V x y ∧ g=15
def side78 (U V : Finset α) (x y : α) (g : Nat) : Prop :=
  mix78 U V x y ∧ (g=14 ∨ g=16)

theorem guard78_before (o : Outward D U) (v : Outward D.rev V)
    (e : D.step t x y) (g : D.rank t y = 15) (h : D.guard78 U V t) :
    (x ∈ U ∧ y ∈ U ∧ D.front U 15 t ∈ D.seen78 U t) ∨
    (x ∈ V ∧ y ∈ V ∧ D.front V 15 t ∈ D.seen78 V t) := by
  obtain ⟨p,q,ps,qs,hp,hq,b⟩ := h
  have xp : p = x := D.rank_inj t ps (D.domain e.2.1).1 (by have := D.exchange e; omega)
  have yq : q = y := D.rank_inj t qs (D.domain e.2.1).2 (hq.trans g.symm)
  subst p q
  rcases b with ⟨n,a⟩|⟨a,n⟩|l|r|⟨_,_,_,_,i,lt,f⟩
  · exact (n (o e a)).elim
  · exact (n (v (D.back_step e) a)).elim
  · exact .inl l
  · exact .inr r
  · exact (D.asymm f.2.1 (D.before e lt.le)).elim

theorem seen78_after (e : D.step t x y) (g : D.rank t y = 15) (a : x ∈ U) (b : y ∈ U) :
    D.front U 15 (t+1) ∈ D.seen78 U (t+1) := by
  have h := D.front_step e U 15
  rw [hit_yes ⟨b,g⟩,hit_yes ⟨a,g⟩] at h
  rw [D.seen78_succ,ite_eq_left ((D.core78_of_step e U).mpr ⟨a,b,g⟩),
    show D.front U 15 (t+1) = D.front U 15 t by omega]
  exact mem_insert_self _ _

theorem guard78_after (o : Outward D U) (v : Outward D.rev V)
    (e : D.step t x y) (g : D.rank t y = 15) : D.guard78 U V (t+1) := by
  have := D.exchange e
  refine ⟨y,x,(D.domain e.2.1).2,(D.domain e.2.1).1,by omega,by omega,?_⟩
  by_cases xu : x ∈ U
  · by_cases yu : y ∈ U
    · exact .inr (.inr (.inl ⟨yu,xu,D.seen78_after e g xu yu⟩))
    · exact .inl ⟨yu,xu⟩
  by_cases yv : y ∈ V
  · by_cases xv : x ∈ V
    · exact .inr (.inr (.inr (.inl ⟨yv,xv,D.seen78_after e g xv yv⟩)))
    · exact .inr (.inl ⟨yv,xv⟩)
  exact .inr (.inr (.inr (.inr ⟨fun h => xu (o e h),yv,xu,
    fun h => yv (v (D.back_step e) h),t,Nat.lt_succ_self _,e⟩)))

theorem carry78 (d : Disjoint U V) (e : D.step t x y) (g : D.rank t y ≠ 15)
    (quiet : ¬side78 U V x y (D.rank t y))
    (hp : p ∈ s) (rk : D.rank t p = k) (slot : k = 14 ∨ k = 15) :
    ∃ z ∈ s, D.rank (t+1) z = k ∧ (z ∈ U ↔ p ∈ U) ∧ (z ∈ V ↔ p ∈ V) ∧
      (p ∉ U → p ∉ V → z = p) := by
  have a := D.exchange e
  have same (near : D.rank t y = 14 ∨ D.rank t y = 16) :
      (x ∈ U ↔ y ∈ U) ∧ (x ∈ V ↔ y ∈ V) ∧ (x ∈ U ∨ x ∈ V) := by
    have h : ¬mix78 U V x y := fun m => quiet ⟨m,near⟩
    unfold mix78 at h
    by_cases both : x ∈ U ∧ y ∈ U
    · exact ⟨iff_of_true both.1 both.2,
        iff_of_false (disjoint_left.mp d both.1) (disjoint_left.mp d both.2),.inl both.1⟩
    have b : x ∈ V ∧ y ∈ V := by_contra fun no => h ⟨both,no⟩
    exact ⟨iff_of_false (disjoint_left.mp d.symm b.1) (disjoint_left.mp d.symm b.2),
      iff_of_true b.1 b.2,.inr b.1⟩
  by_cases px : p=x
  · subst p
    obtain ⟨u,v,h⟩ := same (by omega)
    exact ⟨y,(D.domain e.2.1).2,by omega,u.symm,v.symm,
      fun a b => (h.elim a b).elim⟩
  by_cases py : p=y
  · subst p
    obtain ⟨u,v,h⟩ := same (by omega)
    exact ⟨x,(D.domain e.2.1).1,by omega,u,v,
      fun a b => (h.elim (fun z => a (u.mp z)) (fun z => b (v.mp z))).elim⟩
  exact ⟨p,hp,(D.unchanged e px py).trans rk,Iff.rfl,Iff.rfl,fun _ _ => rfl⟩

theorem no78 (off : ∀ x y, D.step t x y → D.rank t y ≠ 15) (U : Finset α) :
    D.seen78 U (t+1) = D.seen78 U t := by
  have n : ¬D.core78 U t := fun ⟨x,y,e,_,_,g⟩ => off x y e g
  rw [D.seen78_succ,ite_eq_right n]

theorem quiet78 (d : Disjoint U V) (ht : t < D.len)
    (off : ∀ x y, D.step t x y → D.rank t y ≠ 15)
    (no : ∀ x y, D.step t x y → ¬side78 U V x y (D.rank t y)) :
    D.guard78 U V t → D.guard78 U V (t+1) := by
  have pass {p : α} {k : Nat} (hp : p ∈ s) (rk : D.rank t p = k)
      (slot : k = 14 ∨ k = 15) :
      ∃ z ∈ s, D.rank (t+1) z = k ∧ (z ∈ U ↔ p ∈ U) ∧ (z ∈ V ↔ p ∈ V) ∧
        (p ∉ U → p ∉ V → z = p) := by
    by_cases h : ∃ x y, D.step t x y
    · obtain ⟨x,y,e⟩ := h
      exact D.carry78 d e (off x y e) (no x y e) hp rk slot
    · exact ⟨p,hp,(D.idle_rank ht h p).trans rk,Iff.rfl,Iff.rfl,fun _ _ => rfl⟩
  have stable (W : Finset α) : D.front W 15 (t+1) = D.front W 15 t := by
    by_cases h : ∃ x y, D.step t x y
    · obtain ⟨x,y,e⟩ := h
      have eq := D.front_step e W 15
      rw [hit_no (fun b => off x y e b.2),hit_no (fun b => off x y e b.2)] at eq
      omega
    · exact D.idle_front ht h W 15
  rintro ⟨p,q,hp,hq,rp,rq,b⟩
  obtain ⟨i,hi,ri,iu,iv,ip⟩ := pass hp rp (.inl rfl)
  obtain ⟨j,hj,rj,ju,jv,jq⟩ := pass hq rq (.inr rfl)
  refine ⟨i,j,hi,hj,ri,rj,?_⟩
  rw [D.no78 off,D.no78 off,stable,stable]
  simp only [iu,iv,ju,jv]
  rcases b with h|h|h|h|⟨a,b,c,f,k,l,e⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · rw [ip a b,jq c f]
    exact .inr (.inr (.inr (.inr ⟨a,b,c,f,k,by omega,e⟩)))

end
end H30.Leg
