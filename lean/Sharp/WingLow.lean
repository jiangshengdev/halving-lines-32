module

public import Sharp.WingForward
public import Sharp.WingHeld

@[expose] public section

/-! Reduction of the 12/7/7 projection having one low exchange on the
first face and none on the second. -/
namespace H30.Wing
open H30.Finite H28.Finite.Rank
variable {k a b c d i j q t p x y : Nat} {v w l r X Y : List Nat} {strict : Bool}


variable {hs : List Hit} {cs : List Col}

theorem Held.done (h : Held q []) (exactly : spent q + faceLow false [] = 1) : q = 1 := by
  change spent q + 0 = 1 at exactly
  cases h with
  | plain m =>
    by_cases z : q = 0
    · simp [z,spent] at exactly
    · omega
  | extra _ _ _ m => cases m

theorem Held.shrink (h : Held q (v.take (c+1))) (perm : v.Perm (List.range 12))
    (run : LowReach (c+1) (v.drop (c+1)) p q) (valid : c < v.length) :
    ∃ q', Held q' (v.take c) ∧ spent q' = spent q ∧ LowReach c (v.drop c) p q' := by
  rw [List.take_succ_eq_append_getElem valid] at h
  have e : (v.take c).length = c := by rw [List.length_take,min_eq_left valid.le]
  have hp : (v.take c ++ v[c]::v.drop (c+1)).Perm (List.range 12) := by
    rw [← List.drop_eq_getElem_cons valid,List.take_append_drop]
    exact perm
  have z := h.release hp (by rw [e]; exact run)
  rw [e,← List.drop_eq_getElem_cons valid] at z
  exact z

theorem Held.low (h : Held 0 (v.take i)) (perm : v.Perm (List.range 12))
    (run : LowReach i (v.drop i) p 0) (cross : Asc v i w) :
    ∃ q', Held q' (w.take i) ∧ spent q' = 1 ∧ LowReach i (w.drop i) p q' := by
  cases cross with
  | mk l t lt =>
    simp only [List.take_append,List.drop_append,List.take_of_length_le (Nat.le_succ l.length),
      List.drop_eq_nil_of_le (Nat.le_succ l.length),Nat.add_sub_cancel_left,List.nil_append] at h run ⊢
    exact h.cross perm run lt

theorem low_cost (d i : Nat) (pos : 0 < i) (hs : List Hit) :
    faceLow false (stamp d i::hs) = faceLow false hs + if i = 12-d then 1 else 0 := by
  simp only [faceLow,List.countP_cons,stamp,beq_self_eq_true,Bool.true_and,beq_iff_eq]
  split <;> split <;> omega

theorem forward_low (run : Walk cs v w hs) (cols : cs = track 12 d)
    (lo : 7 ≤ d) (perm : v.Perm (List.range 12)) (safe : Held q (v.take (12-d)))
    (paid : LowReach (12-d) (v.drop (12-d)) p q)
    (caps : ∀ h ∈ hs, h.i < (([9] : List Nat)[h.g-h.i-7]?).getD 12)
    (due : spent q + faceLow false hs = 1) :
    ∃ z, LowReach 0 w z 1 ∧ p + three hs ≤ z := by
  induction run generalizing d p q with
  | stop =>
    have h := track_end cols.symm
    rw [show 12-d = 0 by omega,List.take_zero] at safe
    rw [show 12-d = 0 by omega,List.drop_zero,safe.done due] at paid
    exact ⟨p,paid,le_rfl⟩
  | @skip cs u v w hs next ih =>
    obtain ⟨_,e⟩ := track_head cols
    by_cases active : d < 12
    · have eq : 12-d = 12-(d+1)+1 := by omega
      have n := perm.length_eq
      rw [List.length_range] at n
      rw [eq] at safe paid
      obtain ⟨q',h,m,r⟩ := safe.shrink perm paid (by omega)
      exact ih e (by omega) perm h r caps (by rw [m];exact due)
    · rw [show 12-d = 12-(d+1) by omega] at safe paid
      exact ih e (by omega) perm safe paid caps due
  | @take cs u v v' w hs i sw ok next ih =>
    have eq := (track_head cols).1
    subst u
    have h := cap_at lo (caps _ List.mem_cons_self)
    have pos := sw.range.1
    have pv := sw.perm.symm.trans perm
    have caps' : ∀ h ∈ hs, h.i < (([9] : List Nat)[h.g-h.i-7]?).getD 12 :=
      fun _ m => caps _ (List.mem_cons_of_mem _ m)
    change spent q + faceLow false (stamp d i::hs) = 1 at due
    rw [low_cost d i pos hs] at due
    change ∃ z, LowReach 0 w z 1 ∧ p + three (stamp d i::hs) ≤ z
    by_cases side : i = 12-d
    · rw [ite_eq_left side] at due
      have unused : q = 0 := by
        by_contra no
        rw [spent,ite_eq_right no] at due
        omega
      rw [unused] at safe paid
      rw [hidden_cost side.le pos]
      subst i
      obtain ⟨q',held,m,r⟩ := safe.low perm paid sw
      exact ih cols lo pv held r caps' (by omega)
    rw [ite_eq_right side,Nat.add_zero] at due
    have good := safe.move (take_swap sw side)
    rcases lt_or_gt_of_ne side with before|after
    · rw [hidden_cost before.le pos]
      rw [behind_swap sw before] at paid
      exact ih cols lo pv good paid caps' due
    · have bound : 12-d = 0 ∨ (12-d)+(i-(12-d)) < (([9] : List Nat)[5-(12-d)]?).getD 12 := by
        rw [show 5=12-7 by decide]
        omega
      have pay := paid.asc (active_swap sw after) bound
      obtain ⟨z,r,b⟩ := ih cols lo pv good pay caps' due
      have := active_cost after hs
      exact ⟨z,r,by omega⟩

theorem Face.project_low (F : Face 12 7 [9] false v hs) (low : faceLow false hs = 1) :
    ∃ z, LowReach 0 v z 1 ∧ three hs ≤ z := by
  obtain ⟨z,r,s⟩ := forward_low F.path rfl (le_refl 7) (.refl _) Held.start
    .start F.cap (by rw [low];rfl)
  exact ⟨z,r,by simpa using s⟩

theorem pair_low (run : Projection 12 7 7 none 0 hs)
    (pos : capOnBothSides 7 7 [9] [9] hs)
    (left : faceLow false hs = 1) (right : faceLow true hs = 0) :
    ∃ w p q, w.Perm (List.range 12) ∧ LowReach 0 w p 1 ∧
      Reach 12 7 [9] false 0 (complement 12 w) q 0 ∧ three hs ≤ p+q := by
  obtain ⟨z,us,vs,perm,f,g,n,u,v⟩ := two_faces (strict:=false) run pos (by simp)
  obtain ⟨p,h,l⟩ := f.project_low (u.symm.trans left)
  obtain ⟨q,i,r⟩ := g.project (by decide) (v.symm.trans right)
  exact ⟨z,p,q,perm,h,i,by omega⟩

end H30.Wing
