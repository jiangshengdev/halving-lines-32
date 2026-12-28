module

public import Sharp.WingWalk
public import Sharp.WingCut

@[expose] public section

/-! Convert an outward half without low events to a growing-suffix path. -/
namespace H30.Wing
open H30.Finite H28.Finite.Rank
variable {k a b c d i j q t p x y : Nat} {v w l r X Y : List Nat} {strict : Bool}

variable {hs : List Hit} {cs : List Col}

theorem active_cost (hi : 12-d < i) (hs : List Hit) :
    three (stamp d i :: hs) ≤ gain (i-(12-d)) + three hs := by
  simp only [three,List.countP_cons,Hit.three,stamp,decide_eq_true_eq,gain]
  split <;> split <;> omega

theorem hidden_cost (lo : i ≤ 12-d) (pos : 0 < i) (hs : List Hit) :
    three (stamp d i :: hs) = three hs := by
  simp only [three,List.countP_cons,Hit.three,stamp,decide_eq_true_eq]
  rw [ite_eq_right (by omega),Nat.add_zero]

theorem cap_at (n : a ≤ d)
    (h : (stamp d i).i < (X[(stamp d i).g-(stamp d i).i-a]?).getD k) :
    12-d = 0 ∨ i < (X[12-a-(12-d)]?).getD k := by
  simp only [stamp,Nat.add_sub_cancel] at h
  by_cases p : 12 ≤ d
  · exact .inl (by omega)
  · rw [show 12-a-(12-d) = d-a by omega]
    exact .inr h

theorem skip_paid (size : 12-a ≤ k) (lo : a ≤ d)
    (perm : v.Perm (List.range k)) (safe : Safe (reserve k a X) (12-d) v)
    (paid : Reach k a X strict (12-d) (v.drop (12-d)) p q)
    (ctrl : Control strict d q hs) (empty : trace d hs = []) :
    Safe (reserve k a X) (12-(d+1)) v ∧
    Reach k a X strict (12-(d+1)) (v.drop (12-(d+1))) p 0 := by
  by_cases active : d < 12
  · have e : 12-d = 12-(d+1)+1 := by omega
    have n := perm.length_eq
    rw [List.length_range] at n
    have valid : 12-(d+1) < v.length := by omega
    rw [e] at safe paid
    rw [List.drop_eq_getElem_cons valid]
    exact ⟨safe.shrink,paid.release (safe.release perm valid) (ctrl.end_state empty)⟩
  · rw [show 12-(d+1) = 12-d by omega]
    rw [ctrl.central (by omega)] at paid
    exact ⟨safe,paid⟩

theorem forward (run : Walk cs v w hs) (cols : cs = track k d)
    (lo : a ≤ d) (size : 12-a ≤ k)
    (perm : v.Perm (List.range k)) (safe : Safe (reserve k a X) (12-d) v)
    (paid : Reach k a X strict (12-d) (v.drop (12-d)) p q)
    (ctrl : Control strict d q hs)
    (caps : ∀ h ∈ hs, h.i < (X[h.g-h.i-a]?).getD k)
    (low : ∀ h ∈ hs, h.g ≠ 12) :
    ∃ z, Reach k a X strict 0 w z 0 ∧ p + three hs ≤ z := by
  induction run generalizing d p q with
  | stop =>
    have h := track_end cols.symm
    rw [show 12-d = 0 by omega,List.drop_zero,ctrl.central (by omega)] at paid
    exact ⟨p,paid,le_rfl⟩
  | @skip cs u v w hs next ih =>
    obtain ⟨_,e⟩ := track_head cols
    have empty : trace d hs = [] := by
      apply trace_blank
      rw [e] at next
      exact fun _ m => (track_mem next m).2
    obtain ⟨ok,run⟩ := skip_paid size lo perm safe paid ctrl empty
    exact ih e (by omega) perm ok run ctrl.skip caps low
  | @take cs u v v' w hs i sw ok next ih =>
    have eq := (track_head cols).1
    subst u
    have h := cap_at lo (caps _ List.mem_cons_self)
    have no : d+i ≠ 12 := low _ List.mem_cons_self
    have pos := sw.range.1
    have side : i ≠ 12-d := by omega
    have good := safe.advance (by omega) sw side h
    have pv := sw.perm.symm.trans perm
    obtain ⟨q',phase,ctrl'⟩ := Control.move (i:=i) ctrl
    have caps' : ∀ h ∈ hs, h.i < (X[h.g-h.i-a]?).getD k :=
      fun _ m => caps _ (List.mem_cons_of_mem _ m)
    have low' : ∀ h ∈ hs, h.g ≠ 12 := fun _ m => low _ (List.mem_cons_of_mem _ m)
    change ∃ z, Reach k a X strict 0 w z 0 ∧ p + three (stamp d i::hs) ≤ z
    rcases lt_or_gt_of_ne side with before|after
    · rw [hidden_cost before.le pos]
      rw [behind_swap sw before] at paid
      rw [phase.quiet before] at ctrl'
      exact ih cols lo pv good paid ctrl' caps' low'
    · have bound : 12-d = 0 ∨ (12-d)+(i-(12-d)) < (X[12-a-(12-d)]?).getD k := by omega
      have pay := paid.asc (active_swap sw after) bound (phase.suffix after)
      obtain ⟨z,r,b⟩ := ih cols lo pv good pay ctrl' caps' low'
      have := active_cost after hs
      exact ⟨z,r,by omega⟩

theorem Face.project (F : Face k a X strict v hs) (size : 12-a ≤ k)
    (low : faceLow false hs = 0) :
    ∃ z, Reach k a X strict 0 v z 0 ∧ three hs ≤ z := by
  have no (h : Hit) (m : h ∈ hs) : h.g ≠ 12 := by
    intro eq
    have b := List.countP_eq_zero.mp low h m
    exact b (by simp [(track_mem F.path m).1,eq])
  obtain ⟨z,r,s⟩ := forward F.path rfl (le_refl a) size (.refl _) (Safe.start _ _ _)
    .start F.ctrl F.cap no
  exact ⟨z,r,by simpa using s⟩

theorem pair (run : Projection k a b none 0 hs)
    (pos : capOnBothSides a b X Y hs)
    (left : faceLow false hs = 0) (right : faceLow true hs = 0)
    (sizeA : 12-a ≤ k) (sizeB : 12-b ≤ k)
    (test : strict = true → strictOnBothSides hs) :
    ∃ w p q, w.Perm (List.range k) ∧ Reach k a X strict 0 w p 0 ∧
      Reach k b Y strict 0 (complement k w) q 0 ∧ three hs ≤ p+q := by
  obtain ⟨z,us,vs,perm,f,g,n,u,v⟩ := two_faces run pos test
  obtain ⟨p,h,l⟩ := f.project sizeA (u.symm.trans left)
  obtain ⟨q,i,r⟩ := g.project sizeB (v.symm.trans right)
  exact ⟨z,p,q,perm,h,i,by omega⟩

end H30.Wing
