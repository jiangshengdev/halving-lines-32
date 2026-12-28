module

public import Sharp.WingTape

@[expose] public section

/-! Split a projection at the seam. Reflect the second path and
complement its labels, so both halves are read in outward time. -/
namespace H30.Wing
open H30.Finite H28.Finite.Rank
variable {k a b c d i j q t p x y : Nat} {v w l r X Y : List Nat} {strict : Bool}

variable {hs us vs : List Hit} {cs ds : List Col}

def track (k d : Nat) := (List.range (18-d)).map fun i => (⟨false,d+i,k,0⟩ : Col)

theorem track_end (h : track k d = []) : 18 ≤ d := by
  have n := congrArg List.length h
  simp only [track,List.length_map,List.length_range,List.length_nil] at n
  omega

theorem track_step (h : d < 18) : track k d = ⟨false,d,k,0⟩ :: track k (d+1) := by
  unfold track
  rw [show 18-d = 18-(d+1)+1 by omega,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,Nat.add_succ,Nat.add_right_comm d 1 j]

theorem track_head {u : Col} (h : u::cs = track k d) :
    u = ⟨false,d,k,0⟩ ∧ cs = track k (d+1) := by
  have e : d < 18 := by
    have n := congrArg List.length h
    simp only [track,List.length_map,List.length_range,List.length_cons] at n
    omega
  rw [track_step e,List.cons.injEq] at h
  exact h

theorem track_mem (run : Walk (track k d) v w hs) {h : Hit} (m : h ∈ hs) :
    h.second = false ∧ d ≤ h.g-h.i := by
  obtain ⟨u,hu,eq,_⟩ := run.origin m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  rw [eq]
  exact ⟨rfl,by simp [Col.event]⟩

theorem split_walk {cols : List Col} (run : Walk cols v w hs) (e : cols = cs++ds) :
    ∃ z as bs, Walk cs v z as ∧ Walk ds z w bs ∧ hs = as++bs := by
  induction run generalizing cs with
  | stop =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e.symm
    exact ⟨_,_,_,.stop _,.stop _,rfl⟩
  | @skip fs u v w hs tail ih =>
    cases cs with
    | nil =>
      simp only [List.nil_append] at e
      subst ds
      exact ⟨v,[],hs,.stop _,.skip tail,rfl⟩
    | cons f cs =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      obtain ⟨z,as,bs,a,b,rfl⟩ := ih eq
      exact ⟨_,_,_,.skip a,b,rfl⟩
  | @take fs u v z w hs i sw legal rest ih =>
    cases cs with
    | nil =>
      simp only [List.nil_append] at e
      subst ds
      exact ⟨v,[],_,.stop _,.take sw legal rest,rfl⟩
    | cons f cs =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      obtain ⟨u',as,bs,a,b,rfl⟩ := ih (cs:=u::cs) (congrArg (List.cons u) eq)
      exact ⟨_,_,_,.take sw legal a,b,rfl⟩

theorem one_side_blank {side : Bool} (h : ∀ e ∈ hs, e.second ≠ side) :
    faceScript side hs = [] ∧ faceLow side hs = 0 := by
  have p : ((hs.filter Hit.three).filter (fun e => e.second == side)) = [] := by
    exact List.filter_eq_nil_iff.mpr fun e m g => h e (List.mem_filter.mp m).1 (eq_of_beq g)
  exact ⟨by rw [faceScript,p];rfl,List.countP_eq_zero.mpr fun e m g =>
    h e m (eq_of_beq (Bool.and_eq_true_iff.mp g).1)⟩

theorem low_mirror (l : List Hit) : faceLow false (mirrorPath l) = faceLow true l := by
  simp only [faceLow,mirrorPath,List.countP_map,List.countP_reverse,Function.comp_def,Hit.flip]
  simp

theorem three_mirror (l : List Hit) : three (mirrorPath l) = three l := by
  simp only [three,Hit.three,mirrorPath,List.countP_map,List.countP_reverse,Function.comp_def,Hit.flip]
  rfl

theorem script_mirror (l : List Hit) :
    faceScript false (mirrorPath l) = (faceScript true l).reverse := by
  simp only [faceScript,Hit.three,mirrorPath,List.filter_map,List.map_map,List.filter_reverse,
    List.map_reverse,Function.comp_def,Hit.flip]
  simp [Hit.three, -Bool.decide_and]
  rfl

theorem right_track (p : Walk (side k b k 0 true).reverse v (List.range k).reverse hs)
    (bound : ∀ x ∈ v, x < k) : Walk (track k b) (List.range k) (complement k v) (mirrorPath hs) := by
  have path := p.reflected bound
  have e : (side k b k 0 true).map Col.flip = track k b := by
    simp [side,track,List.map_map,Function.comp_def,Col.flip]
  have r : complement k (List.range k).reverse = List.range k := by
    unfold complement
    rw [List.map_reverse]
    exact (congrArg List.reverse (complement_range k)).trans (List.reverse_reverse _)
  rw [List.reverse_reverse,e,r] at path
  exact path

structure Face (k a : Nat) (X : List Nat) (strict : Bool)
    (v : List Nat) (hs : List Hit) : Prop where
  path : Walk (track k a) (List.range k) v hs
  cap : ∀ h ∈ hs, h.i < (X[h.g-h.i-a]?).getD k
  ctrl : Control strict a 0 hs

theorem face_of (run : Walk (track k a) (List.range k) v hs)
    (cap : ∀ h ∈ hs, ∀ n, X[h.g-h.i-a]? = some n → h.i < n)
    (tight : strict = true → ∀ d, trace d hs = [] ∨ Rhythm (trace d hs) 1) :
    Face k a X strict v hs := by
  refine ⟨run,?_,⟨?_,?_⟩⟩
  · intro h m
    cases e : X[h.g-h.i-a]? with
    | none => simpa using (run.origin m).choose_spec.2.2.2
    | some n => exact cap h m n e
  · split
    · rename_i h
      exact pending_start (tight h.1 a)
    · rfl
  · exact fun d _ st _ => pending_start (tight st d)

theorem two_faces (run : Projection k a b none 0 hs)
    (pos : capOnBothSides a b X Y hs) (test : strict = true → strictOnBothSides hs) :
    ∃ w us vs, w.Perm (List.range k) ∧ Face k a X strict w us ∧
      Face k b Y strict (complement k w) vs ∧ three hs = three us + three vs ∧
      faceLow false hs = faceLow false us ∧ faceLow true hs = faceLow false vs := by
  have run' : Walk (track k a ++ (side k b k 0 true).reverse) (List.range k)
      (List.range k).reverse hs := by
    have eq : side k a k 0 false = track k a := by simp [side,track]
    rw [← eq]
    exact run
  obtain ⟨z,l,m,left,right,rfl⟩ := split_walk run' rfl
  have inverse := right_track right (fun x hx => List.mem_range.mp (left.perm.mem_iff.mpr hx))
  have hl : ∀ h ∈ l, h.second = false := fun _ h => (track_mem left h).1
  have hm : ∀ h ∈ m, h.second = true := by
    intro h u
    have no := (track_mem inverse (h:=h.flip)
      (List.mem_map.mpr ⟨h,List.mem_reverse.mpr u,rfl⟩)).1
    simpa [Hit.flip] using no
  have bl := one_side_blank (side:=true) (hs:=l) (fun h u => by simp [hl h u])
  have bm := one_side_blank (side:=false) (hs:=m) (fun h u => by simp [hm h u])
  refine ⟨z,l,mirrorPath m,left.perm.symm,face_of left ?_ ?_,face_of inverse ?_ ?_,?_,?_,?_⟩
  · intro h u n e
    apply pos h (List.mem_append.mpr (.inl u)) n
    simp [hl h u,e]
  · intro st d
    have h := test st false d
    simpa only [trace,faceScript_append,bm.1,List.append_nil] using h
  · intro h u n e
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp u
    have w := List.mem_reverse.mp hg
    apply pos g (List.mem_append.mpr (.inr w)) n
    rw [ite_eq_left (hm _ w)]
    exact e
  · intro st d
    have h := test st true d
    simp only [faceScript_append,bl.1,List.nil_append] at h
    rw [trace,script_mirror,bandColumn_reverse]
    exact h.imp (fun z => by rw [z];rfl) Rhythm.reverse
  · rw [three_append,three_mirror]
  · rw [faceLow_append,bm.2,Nat.add_zero]
  · rw [faceLow_append,bl.2,Nat.zero_add,low_mirror]

end H30.Wing
