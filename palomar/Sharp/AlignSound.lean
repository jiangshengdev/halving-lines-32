module

public import Sharp.AlignLocal

@[expose] public section

/-! A Bellman certificate covers paths of arbitrary length, including
zero-reward cycles. During a run one can forget a subset of required
cells. The cells still required must belong to the initial mask and
must be disjoint from the record already read. -/
namespace H30.Align.Check
open H28.Finite.Bytes H30.Join

variable {b : Book} {f : Frame} {i j l z n p : Nat}
variable {lu lv : List (Nat × Nat)}

def Visited (b : Book) (i p : Nat) (f : Frame) (lu : List (Nat × Nat)) (n l z : Nat) : Prop :=
  ∃ j, j < b.size ∧ frame (b.row j) = f ∧
    owe (b.row j) + l = owe (b.row i) ∧ pass (b.row j) + z = pass (b.row i) ∧
    (need (b.row j) &&& need (b.row i)) = need (b.row j) ∧
    (need (b.row j) &&& bandMask lu) = 0 ∧
    (0 < score (b.pay (b.row j)) p →
      n + score (b.pay (b.row j)) p ≤ score (b.pay (b.row i)) p)

theorem forward (verified : Certified b) (first : i < b.size) (hp : p < width)
    (h : Run b.total (frame (b.row i)) f lu lv n l z)
    (low : l ≤ owe (b.row i)) (zz : z ≤ pass (b.row i)) : Visited b i p f lu n l z := by
  induction h with
  | nil =>
    exact ⟨i,first,rfl,rfl,rfl,Nat.and_self _,Nat.and_zero _,fun _ => Nat.le_of_eq (Nat.zero_add _)⟩
  | @step f u v n l z before e ok ih =>
    obtain ⟨j,hj,rfl,debt,ticket,left,seen,bound⟩ := ih (by omega) (by omega)
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (verified j hj)).2 e (outgoing_all ok)
    have le : e.low ≤ owe (b.row j) := by omega
    have ze : e.ticket ≤ pass (b.row j) := by omega
    simp only [move,ok,decide_eq_true le,decide_eq_true ze,Bool.and_self,ite_true,
      Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,weaken] at h
    obtain ⟨⟨⟨⟨⟨⟨idx,shape⟩,dl⟩,dz⟩,wm⟩,cm⟩,bgt⟩ := h
    refine ⟨_,idx,shape,by omega,by omega,mask_trans wm left,?_,?_⟩
    · rw [bandMask_append,Nat.and_or_distrib_left,mask_empty wm seen,cm,Nat.zero_or]
    · intro positive
      have payment := beats_sound bgt hp (by unfold Edge.gain;split <;> decide) positive
      have earlier := bound (by omega)
      omega

theorem terminal (verified : Certified b) (idx : j < b.size) {y : List Nat}
    (ym : y ∈ Budget.vectors 12 b.m) (atEnd : startOK b.a b.total.flip y (frame (b.row j)).flip = true)
    (noDebt : owe (b.row j) = 0) (clear : need (b.row j) = 0) :
    0 < score (b.pay (b.row j)) (index y) := by
  obtain ⟨phase,cut⟩ := terminal_gate atEnd
  have h := (Bool.and_eq_true_iff.mp (verified j idx)).1
  simp only [finalTest,noDebt,clear,phase,cut,beq_self_eq_true,Bool.and_self,ite_true] at h
  have a := List.all_eq_true.mp h y ym
  simpa only [atEnd,Bool.not_true,Bool.false_or,decide_eq_true_eq] using a

theorem sound {r : Arc} (verified : Certified b) (start : startTest b r i = true) :
    r.Sound := by
  simp only [startTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,weaken] at start
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ra,rk⟩,rb⟩,rm⟩,size⟩,idx⟩,sf⟩,debt⟩,tk⟩,request⟩,values⟩ := start
  intro y ym n h
  rw [ra,rk,rb,rm] at h
  rw [rb,rm] at ym
  have result := List.all_eq_true.mp values y ym
  simp only [Bool.and_eq_true,decide_eq_true_eq] at result
  obtain ⟨u,v,⟨first,last,spent,s₀,run,s₁,allow⟩,cover,_⟩ := h
  have same : first = frame (b.row i) := start_unique size s₀ sf
  subst first
  have path := forward verified idx result.1 run debt.ge (allow.trans tk.ge)
  obtain ⟨j,hj,rfl,low,_,remain,seen,bound⟩ := path
  have empty := mask_trans (mask_trans remain request) cover
  have clear : need (b.row j) = 0 := empty.symm.trans seen
  have endpos := terminal verified hj ym s₁ (by omega) clear
  have cap := bound endpos
  omega

def Interval (b : Book) (l r : Nat) := ∀ i, l ≤ i → i < r → checkRow b i = true

theorem merge {a c d : Nat} (left : Interval b a c) (right : Interval b c d) :
    Interval b a d := by
  intro i lo hi
  by_cases h : i < c
  · exact left i lo h
  · exact right i (Nat.le_of_not_lt h) hi

theorem certify (whole : Interval b 0 b.size) : Certified b := fun i => whole i (Nat.zero_le _)

theorem arcs_sound {pairs : List (Arc × Nat)} (verified : Certified b)
    (ok : pairs.all (fun p => startTest b p.1 p.2) = true) :
    ∀ r ∈ pairs.map Prod.fst, r.Sound := by
  intro r hr
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp hr
  exact sound verified (List.all_eq_true.mp ok p m)

end H30.Align.Check
