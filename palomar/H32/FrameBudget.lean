module
public import H32.Frame
public import Sharp.Mixed
public import Sharp.Row
public import Sharp.SortDepth
@[expose] public section

/-! Resident, mixed and row lemmas at the 78 threshold. The shared
Sharp modules prove the corresponding implications in the stricter Scene
for 79. Here the resident budget is three and the band floor is 147.
Only the relevant proofs from the shared port are specialized below. -/
namespace H30.Frame78
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y z : α} {r t j k : Nat}

/- Adapted from Sharp.Residents. -/
section
variable (P : Frame78 r A B C)
include P
theorem last (hx : x ∈ B.home r) : r+3 ≤ A.rank A.len x := by
  have := P.ab.ranks (B.home_sub _ hx)
  have := B.stays hx (Nat.zero_le _)
  have := P.size
  omega

theorem first (hx : x ∈ C.home r) : r+3 ≤ A.rank 0 x := by
  have := P.ca.ranks (C.home_sub _ hx)
  have := C.stays hx le_rfl
  have := P.size
  omega

theorem disj : Disjoint (A.home r) (B.home r) := by
  apply disjoint_left.mpr
  intro x hx hy
  have := P.last hy
  have := A.stays hx le_rfl
  omega

theorem cap : (A.home r).card ≤ r := by
  rw [← A.home_low (Nat.zero_le _) le_rfl]
  exact le_trans (card_le_card (filter_subset_filter _ (A.home_sub r)))
    (A.full 0 (by have := P.size;omega)).le

theorem right : Outward A (B.home r) := by
  intro t x y e hy
  by_contra xout
  obtain ⟨u,l,high⟩ := B.leaves (A.domain e.2.1).1 xout
  have n := (P.toChain.one (x:=x) (y:=y) ⟨t,.inl e⟩).1
  have pre := (P.ab y x).mp (A.after e e.1 le_rfl)
  have cmp := B.rank_lt ((B.no_meet n l).mpr pre)
  have := B.stays hy l
  omega

theorem left : Outward A.rev (C.home r) := P.dual.right

theorem from_left (e : A.step t x y) (hx : x ∈ C.home r) : y ∈ C.home r :=
  P.left (A.back_step e) hx

theorem population : (A.home r).card + (B.home r).card + (C.home r).card +
    (spare r A B C).card = 2*r+3 := by
  have h := card_sdiff_add_card_eq_card
    (union_subset (union_subset (A.home_sub r) (B.home_sub r)) (C.home_sub r))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨P.rot.rot.disj.symm,P.rot.disj⟩),
    card_union_of_disjoint P.disj,P.size] at h
  exact (Nat.add_comm _ _).trans h

theorem balance (lo : r ≤ k) (hi : k ≤ r+3) (ht : t ≤ A.len) :
    (A.home r).card + A.front (B.home r) k t + A.front (C.home r) k t +
      A.front (spare r A B C) k t = k := by
  have sub := union_subset (union_subset (A.home_sub r) (B.home_sub r)) (C.home_sub r)
  have h := A.front_union (disjoint_sdiff_self_right : Disjoint
    (A.home r ∪ B.home r ∪ C.home r) (spare r A B C)) k t
  rw [union_sdiff_of_subset sub,
    A.full t (by have := P.size;omega),
    A.front_union (disjoint_union_left.mpr ⟨P.rot.rot.disj.symm,P.rot.disj⟩),
    A.front_union P.disj,A.home_low ht lo] at h
  exact h.symm

theorem drop (lo : r ≤ k) (hi : k ≤ r+3) :
    A.exits (B.home r) k + A.front (spare r A B C) k 0 + (A.home r).card = k := by
  have h := P.balance lo hi (Nat.zero_le _)
  have e := Outward.drop P.right k
  rw [A.all_high (fun _ m => hi.trans (P.first m))] at h
  rw [A.all_high (fun _ m => hi.trans (P.last m))] at e
  omega
end

/- Adapted from Sharp.Split. -/
section
variable (P : Frame78 r A B C)
include P

theorem split_gate (lo : r ≤ k) :
    A.gate k = A.exits (B.home r) k + A.inside (B.home r) k + A.inside (C.home r) k +
      ∑ z ∈ spare r A B C, A.push z k := by
  unfold Leg.push
  rw [A.sum_by_push (spare r A B C) (fun _ _ g => g=k)]
  unfold Leg.gate Leg.count Leg.exits Leg.inside Leg.internal Leg.mass
  rw [← span.add (Nat.zero_le _),← span.add (Nat.zero_le _),← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  unfold Leg.depart
  by_cases h : ∃ x y, A.step t x y
  · obtain ⟨x,y,e⟩ := h
    simp only [A.atom_step e]
    by_cases g : A.rank t y = k
    · have a := (A.home_away e (lo.trans g.ge)).1
      have dom := (A.domain e.2.1).1
      by_cases b : x ∈ B.home r
      · have c := disjoint_left.mp P.rot.disj b
        by_cases d : y ∈ B.home r <;> simp [g,mem_spare,a,b,c,d,hit]
      · by_cases c : x ∈ C.home r
        · have d := P.from_left e c
          simp [g,mem_spare,a,b,c,d,hit]
        · simp [g,mem_spare,a,b,c,dom,hit]
    · simp [g,hit]
  · simp only [A.atom_idle h,Nat.add_zero]

theorem low_charge :
    r + A.inside (B.home r) r + A.inside (C.home r) r ≤
      A.gate r + (A.home r).card := by
  have eq := P.drop (k:=r) le_rfl (by omega)
  have h : A.front (spare r A B C) r 0 ≤ ∑ z ∈ spare r A B C, A.push z r := by
    rw [A.front_sum]
    exact Rows.sum_mono fun _ m =>
      A.push_low (mem_spare.mp m).1 (mem_spare.mp m).2.1
  rw [P.split_gate le_rfl];omega

theorem budget : r + (spare r A B C).card + used r A B C ≤ 16 := by
  have := P.low
  unfold total3 at this
  have := P.population
  have := P.low_charge
  have := P.rot.low_charge
  have := P.rot.rot.low_charge
  unfold used innerLow
  omega

theorem tight_exits (tight : r + (spare r A B C).card + used r A B C = 16) :
    A.front (spare r A B C) r 0 = ∑ z ∈ spare r A B C, A.push z r := by
  have h := P.low
  unfold total3 at h
  rw [P.split_gate le_rfl] at h
  have := P.population
  have := P.rot.low_charge
  have := P.rot.rot.low_charge
  have := P.drop (k:=r) le_rfl (by omega)
  apply le_antisymm
  · rw [A.front_sum]
    exact Rows.sum_mono fun _ m => A.push_low (mem_spare.mp m).1 (mem_spare.mp m).2.1
  · unfold used innerLow at tight
    omega

theorem tight_low (tight : r + (spare r A B C).card + used r A B C = 16) :
    total3 A B C r = 13 := by
  have h := P.low
  unfold total3 at h ⊢
  have := P.population
  have := P.low_charge
  have := P.rot.low_charge
  have := P.rot.rot.low_charge
  unfold used innerLow at tight
  omega
end

theorem few (P : Frame78 r A B C) : (spare r A B C).card ≤ 3 := by
  have := P.budget
  have := P.sizes
  omega

theorem usage (P : Frame78 13 A B C) : (spare 13 A B C).card + used 13 A B C ≤ 3 := by
  have := P.budget
  omega

theorem tight_band (P : Frame78 13 A B C)
    (h : (spare 13 A B C).card + used 13 A B C = 3) :
    total3 A B C 14 + total3 A B C 15 + total3 A B C 16 = 147 := by
  have := P.tight_low (by omega)
  have c := P.cost
  have v := P.many
  simp only [Nat.reduceAdd] at c v
  omega

/- Adapted from Sharp.MixedPotential. -/
section
variable (P : Frame78 r A B C)
include P

theorem grows (hz : z ∉ C.home r) (tj : t ≤ j) (hi : j ≤ A.len)
    (m : y ∈ C.home r) (pre : A.R t y z) : A.R j y z := by
  refine (A.total j (A.domain pre).1 (A.domain pre).2 (A.ne pre)).resolve_right ?_
  intro h
  obtain ⟨_,_,_,e⟩ := A.change tj hi pre h
  exact hz (P.from_left e m)

theorem credit_mono (hz : z ∈ spare r A B C) (tj : t ≤ j) (hi : j ≤ A.len) :
    A.credit (C.home r) (spare r A B C) z t ≤ A.credit (C.home r) (spare r A B C) z j :=
  Nat.add_le_add (A.prior_lift fun _ m => P.grows (mem_spare.mp hz).2.2.2 tj hi m)
    (A.passed_mono _ _ tj hi)

theorem credit_strict (hz : z ∈ spare r A B C) (e : A.step t z y) (lo : r ≤ A.rank t y) :
    A.credit (C.home r) (spare r A B C) z t <
      A.credit (C.home r) (spare r A B C) z (t+1) := by
  have mono : ∀ v ∈ C.home r, A.R t v z → A.R (t+1) v z :=
    fun _ m => P.grows (mem_spare.mp hz).2.2.2 (Nat.le_succ _) e.1 m
  by_cases m : y ∈ C.home r
  · exact Nat.add_lt_add_of_lt_of_le (A.prior_raise mono e m)
      (A.passed_mono _ _ (Nat.le_succ t) e.1)
  · have hy : y ∈ spare r A B C :=
      mem_spare.mpr ⟨(A.domain e.2.1).2,(A.home_away e lo).2,
        fun v => (mem_spare.mp hz).2.2.1 (P.right e v),m⟩
    exact Nat.add_lt_add_of_le_of_lt (A.prior_lift mono) (A.passed_strict e hy)

theorem credit_lower (hz : z ∈ spare r A B C) (ht : t ≤ A.len) (lo : r ≤ A.rank t z) :
    r - (A.home r).card - A.prior (spare r A B C) 0 z - A.prior (B.home r) 0 z ≤
      A.credit (C.home r) (spare r A B C) z t := by
  have past := A.prior_passed (spare r A B C) z (Nat.zero_le t) ht
  have down : A.prior (B.home r) t z ≤ A.prior (B.home r) 0 z :=
    A.prior_lift fun _ m => Outward.precedes P.right m (mem_spare.mp hz).2.2.1 (Nat.zero_le _) ht
  have high (U : Finset α) (su : U ⊆ s) : A.front U r t ≤ A.prior U t z := by
    rw [A.prior_eq su (mem_spare.mp hz).1]
    exact A.front_mono U _ lo
  have := high (B.home r) (B.home_sub _)
  have := high (C.home r) (C.home_sub _)
  have := high (spare r A B C) (fun _ m => (mem_spare.mp m).1)
  have := P.balance (k:=r) le_rfl (by omega) ht
  unfold Leg.credit
  omega

theorem credit_upper (hz : z ∈ spare r A B C) (ht : t ≤ A.len) (hi : A.rank t z < r+3) :
    A.credit (C.home r) (spare r A B C) z t <
      (r+3-(A.home r).card-A.prior (spare r A B C) A.len z) +
      A.passed (spare r A B C) A.len z := by
  have past := A.prior_passed (spare r A B C) z ht le_rfl
  have bound := P.balance (k:=r+3) (by omega) le_rfl ht
  have v : A.prior (C.home r) t z ≤ A.front (C.home r) (r+3) t := by
    rw [A.prior_eq (C.home_sub _) (mem_spare.mp hz).1]
    exact A.front_mono _ _ hi.le
  have sub : spare r A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have f := A.front_mono (spare r A B C) t hi
  rw [A.inc_front sub hz _ rfl,← A.prior_eq sub (mem_spare.mp hz).1] at f
  unfold Leg.credit
  omega
end

/- Adapted from Sharp.MixedFree. -/
section
variable (P : Frame78 r A B C)
include P

theorem free_interval (hz : z ∈ spare r A B C) :
    A.mass (fun x _ g => x=z ∧ wide r g) +
      (r - (A.home r).card - A.prior (spare r A B C) 0 z - A.prior (B.home r) 0 z) ≤
    min (A.rev.prior (C.home r) 0 z) (r+3-(A.home r).card-A.rev.prior (spare r A B C) 0 z)
      + A.passed (spare r A B C) A.len z := by
  rw [A.prior_flipped,A.prior_flipped]
  apply A.charged_interval (A.credit (C.home r) (spare r A B C) z) z r _ _ (P.credit_mono hz)
  · obtain ⟨t,ht,lo⟩ := A.leaves (mem_spare.mp hz).1 (mem_spare.mp hz).2.1
    have h := (P.credit_lower hz ht lo).trans (P.credit_mono hz ht le_rfl)
    have := A.prior_bound hz A.len
    have := P.few
    unfold Leg.credit at h
    omega
  · intro t y e g
    unfold wide at g
    have near := (A.exchange e).1
    have h := P.credit_mono hz (show t+1 ≤ A.len from e.1) le_rfl
    have up := P.credit_upper hz e.1.le (by omega)
    have strict := P.credit_strict hz e (by omega)
    refine ⟨P.credit_lower hz e.1.le (by omega),?_,strict⟩
    unfold Leg.credit at h strict up ⊢
    omega

theorem free_initial (hz : z ∈ spare r A B C) (lo : r ≤ k) (hi : k ≤ r+3) :
    k ≤ (A.home r).card + A.prior (spare r A B C) 0 z + A.prior (B.home r) 0 z ∨
      hit (A.rank 0 z < k) = 1 := by
  by_cases q : A.rank 0 z < k
  · exact .inr (hit_yes q)
  left
  have b := P.balance lo hi (Nat.zero_le _)
  rw [A.all_high (fun _ m => hi.trans (P.first m))] at b
  have v : k ≤ A.rank 0 z := Nat.le_of_not_lt q
  have i := A.front_mono (spare r A B C) 0 v
  have x := A.front_mono (B.home r) 0 v
  rw [A.prior_eq (B.home_sub _) (mem_spare.mp hz).1,
    A.prior_eq (show spare r A B C ⊆ s from fun _ m => (mem_spare.mp m).1) (mem_spare.mp hz).1]
  omega

theorem free_charge (hz : z ∈ spare r A B C) :
    A.push z (r+1) + A.push z (r+2) + A.push z (r+3) + (r+3-(A.home r).card) ≤
      hit (A.rank 0 z < r+1) + hit (A.rank 0 z < r+2) + hit (A.rank 0 z < r+3) +
      A.prior (spare r A B C) 0 z +
      min (A.prior (B.home r) 0 z) (r+3-(A.home r).card-A.prior (spare r A B C) 0 z) +
      min (A.rev.prior (C.home r) 0 z) (r+3-(A.home r).card-A.rev.prior (spare r A B C) 0 z) +
      A.passed (spare r A B C) A.len z := by
  have h := P.free_interval hz
  rw [A.wide_card r (fun x _ => x=z)] at h
  have := P.free_initial hz (k:=r+1) (by omega) (by omega)
  have := P.free_initial hz (k:=r+2) (by omega) (by omega)
  have := P.free_initial hz (k:=r+3) (by omega) (by omega)
  unfold Leg.push
  omega

theorem free_total :
    (∑ z ∈ spare r A B C, A.push z (r+1)) + (∑ z ∈ spare r A B C, A.push z (r+2)) +
    (∑ z ∈ spare r A B C, A.push z (r+3)) +
      (spare r A B C).card * (r+3-(A.home r).card) ≤
      A.front (spare r A B C) (r+1) 0 + A.front (spare r A B C) (r+2) 0 +
      A.front (spare r A B C) (r+3) 0 + Lengths.pairs (spare r A B C).card +
      A.charge (B.home r) (spare r A B C) (r+3-(A.home r).card) +
      A.rev.charge (C.home r) (spare r A B C) (r+3-(A.home r).card) +
      A.zz (spare r A B C) := by
  have sub : spare r A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have ranks : (∑ z ∈ spare r A B C, A.prior (spare r A B C) 0 z) =
      Lengths.pairs (spare r A B C).card := by
    simpa only [Nat.sub_zero] using A.prior_sum sub 0
  have h := Rows.sum_mono (U:=spare r A B C) (fun _ m => P.free_charge m)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,ranks] at h
  simp only [Leg.charge,Leg.zz,Leg.front_sum]
  exact h
end

/- Adapted from Sharp.Mixed. -/
section
variable (P : Frame78 r A B C)
include P

theorem mixed_arc :
    A.volume r + (spare r A B C).card * (r+3-(A.home r).card) ≤
      A.area (B.home r) r + A.area (C.home r) r +
      3*(r+2-(A.home r).card) + Lengths.pairs (spare r A B C).card +
      A.charge (B.home r) (spare r A B C) (r+3-(A.home r).card) +
      A.rev.charge (C.home r) (spare r A B C) (r+3-(A.home r).card) +
      A.zz (spare r A B C) := by
  have := P.cap
  have := P.drop (k:=r+1) (by omega) (by omega)
  have := P.drop (k:=r+2) (by omega) (by omega)
  have := P.drop (k:=r+3) (by omega) (by omega)
  have := P.free_total
  unfold Leg.volume
  rw [A.area_eq,A.area_eq,P.split_gate (by omega),P.split_gate (by omega),P.split_gate (by omega)]
  omega

theorem mixed_total :
    147 + (spare r A B C).card*(r+6+(spare r A B C).card) ≤
      earned r A B C + earned r B C A + earned r C A B +
      3*(r+3+(spare r A B C).card) + 4*Lengths.pairs (spare r A B C).card := by
  have sub : spare r A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have := P.toChain.zz_total sub
  have := P.cap
  have := P.rot.cap
  have := P.rot.rot.cap
  have := P.population
  have dims : r+6+(spare r A B C).card =
      (r+3-(A.home r).card) + (r+3-(B.home r).card) + (r+3-(C.home r).card) := by omega
  have a := P.mixed_arc
  have b := P.rot.mixed_arc
  have c := P.rot.rot.mixed_arc
  have n : 147 ≤ A.volume r + B.volume r + C.volume r := by
    have h := P.many
    unfold total3 at h
    unfold Leg.volume
    omega
  rw [dims,Nat.mul_add,Nat.mul_add]
  unfold earned
  rw [spare_rot r B C A,spare_rot r A B C] at c ⊢
  rw [spare_rot r A B C] at b
  omega
end

/- Adapted from Sharp.Row. -/
section
variable {M N : Finset (α × α)} {S T : Nat}
variable (P : Frame78 r A B C)
include P

theorem row_side (h : Share A (B.home r) M N)
    (allow : 3 + A.inside (B.home r) r + ((B.home r).card-(S+1)) ≤ T) :
    A.area (B.home r) r + (∑ x ∈ B.home r, (Rows.row M x - T)) +
      Lengths.pairs ((B.home r).card-S) ≤
    M.card + (∑ y ∈ B.home r, (Rows.row N y - S)) +
      A.rowBonus (B.home r) (spare r A B C) (r+3-(A.home r).card) S := by
  apply h.charge_wide (B.home_sub r) P.right allow
  intro y hy t ht g
  obtain ⟨lo,hi⟩ := g
  have balance := P.balance (show r ≤ A.rank t y by omega) hi ht
  have sub : spare r A B C ⊆ s := fun _ m => (mem_spare.mp m).1
  have dis : Disjoint (B.home r) (spare r A B C) :=
    disjoint_left.mpr fun _ m z => (mem_spare.mp z).2.2.1 m
  have := Outward.front_or_later P.right (B.home_sub r) sub dis hy ht
  rw [A.prior_eq (B.home_sub r) (B.home_sub r hy)]
  omega

/-- Inequality (2). Both triangular losses are kept on the left so there
is no need to make a convention about negative differences. -/
theorem row_bound (hs : 3 + C.inside (B.home r) r ≤ S)
    (ht : 3 + A.inside (B.home r) r ≤ T)
    (hst : (B.home r).card + 2 + max (A.inside (B.home r) r) (C.inside (B.home r) r) ≤ S+T) :
    A.area (B.home r) r + C.area (B.home r) r +
      Lengths.pairs ((B.home r).card-S) + Lengths.pairs ((B.home r).card-T) ≤
    Lengths.pairs (B.home r).card +
      A.rowBonus (B.home r) (spare r A B C) (r+3-(A.home r).card) S +
      C.rev.rowBonus (B.home r) (spare r A B C) (r+3-(C.home r).card) T := by
  obtain ⟨M,N,h,k⟩ := P.toChain.assign (B.home r)
  have first := P.row_side (S:=S) (T:=T) h (by omega)
  have second := P.rot.rot.dual.row_side (S:=T) (T:=S) k
    (by simp only [Leg.rev_home,Leg.inside_rev]; omega)
  rw [spare_dual,spare_rot,spare_rot] at second
  simp only [Leg.rev_home,Leg.area_rev] at second
  have total := h.total (B.home_sub r)
  omega
end

/- Adapted from Sharp.SortDepth. -/
section
variable (P : Frame78 r A B C)
include P

theorem spare_threshold (e : A.step t x y) (hy : y ∈ B.home r)
    (hz : z ∈ spare r A B C)
    (sh : A.depth r (B.home r) t y ≤
      (A.home r).card + A.prior (spare r A B C) 0 z) :
    A.prior (B.home r) t y < A.prior (B.home r) 0 z := by
  have sub : spare r A B C ⊆ A.others r (B.home r) := by
    intro p m
    obtain ⟨ps,a,b,_⟩ := mem_spare.mp m
    exact A.mem_others.mpr ⟨ps,a,b⟩
  have := P.few
  have := P.cap
  have := A.prior_bound hz 0
  exact A.depth_threshold P.right sub e hy hz (by omega) sh
end

end
end H30.Frame78
