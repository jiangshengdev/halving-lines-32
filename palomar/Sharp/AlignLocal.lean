module

public import Sharp.AlignCheck

@[expose] public section

/-! Endpoint and move completeness for the finite alignment checker. -/
namespace H30.Align.Check

private theorem add_inj (p : Count) {c d : Hue} (e : p.add c = p.add d) : c=d := by
  cases c <;> cases d <;> simp [Count.add,mark] at e ⊢

private theorem right_v {a k m b : Nat} {x : List Nat} {f : Frame}
    (size : a+k+m=15) (h : startOK a ⟨k,m,b⟩ x f = true) : f.z = .v := by
  simp only [startOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,p⟩,u⟩,z⟩,_⟩ := h
  have d : f.cut 16 = (f.cut 15).add f.z := rfl
  rw [d,p] at u z
  simp only [Count.add,initialCount] at u z
  cases e : f.z <;> rw [e] at u z <;> simp [mark] at u z <;> omega

theorem start_unique {a k m b : Nat} {x : List Nat} {f g : Frame} (size : a+k+m=15)
    (h : startOK a ⟨k,m,b⟩ x f = true) (r : startOK a ⟨k,m,b⟩ x g = true) : f=g := by
  have fz := right_v size h
  have gz := right_v size r
  simp only [startOK,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h r
  obtain ⟨⟨⟨⟨⟨⟨⟨p₁,a₁⟩,b₁⟩,c₁⟩,d₁⟩,_⟩,_⟩,_⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨p₂,a₂⟩,b₂⟩,c₂⟩,d₂⟩,_⟩,_⟩,_⟩ := r
  have u : f.p=g.p := a₁.trans a₂.symm
  have w : f.w=g.w := add_inj (f.cut 12) (by
    have h := b₁.trans b₂.symm
    change (f.cut 12).add _ = (g.cut 12).add _ at h
    rwa [a₂,← a₁] at h)
  have t : f.x=g.x := add_inj (f.cut 13) (by
    have h := c₁.trans c₂.symm
    change (f.cut 13).add _ = (g.cut 13).add _ at h
    rwa [b₂,← b₁] at h)
  have s : f.y=g.y := add_inj (f.cut 14) (by
    have h := d₁.trans d₂.symm
    change (f.cut 14).add _ = (g.cut 14).add _ at h
    rwa [c₂,← c₁] at h)
  cases f;cases g
  simp only [Frame.mk.injEq]
  exact ⟨u,w,t,s,fz.trans gz.symm,p₁.trans p₂.symm⟩

theorem terminal_gate {a k m b : Nat} {x : List Nat} {f : Frame}
    (h : startOK a ⟨k,m,b⟩ x f.flip = true) : f.after14 = true ∧ (f.cut 15).u = 0 := by
  simp only [startOK,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨t,_⟩,_⟩,_⟩,p⟩,_⟩,_⟩,_⟩ := h
  have q : (f.flip.cut 15).v = 0 := congrArg Count.v p
  have m (c : Hue) : mark c.flip .v = mark c .u := by cases c <;> rfl
  simp only [Frame.flip,Frame.cut,Count.add,Count.flip,m,Bool.not_not] at q t ⊢
  exact ⟨t,q⟩

theorem outgoing_all {e : Edge} {f : Frame} {total : Count}
    (ok : e.legal total f = true) : e ∈ outgoing f := by
  obtain ⟨g,l,r⟩ := e
  simp only [Edge.legal,Bool.and_eq_true] at ok
  obtain ⟨_,ok⟩ := ok
  split at ok <;> try simp only [Bool.and_eq_true,beq_iff_eq] at ok
  · obtain ⟨rfl,_⟩ := ok
    cases l <;> simp [outgoing]
  · obtain ⟨⟨rfl,rfl⟩,_⟩ := ok
    simp [outgoing]
  · obtain ⟨⟨rfl,rfl⟩,_⟩ := ok
    simp [outgoing]
  · obtain ⟨⟨rfl,rfl⟩,_⟩ := ok
    simp [outgoing]
  · obtain ⟨rfl,_⟩ := ok
    cases r <;> simp [outgoing]
  · contradiction

theorem mask_trans {a b c : Nat} (x : (a &&& b) = a) (y : (b &&& c) = b) :
    (a &&& c) = a :=
  calc
    a &&& c = (a &&& b) &&& c := by rw [x]
    _ = a := by rw [Nat.and_assoc,y,x]

theorem mask_empty {a b c : Nat} (x : (a &&& b) = a) (y : (b &&& c) = 0) :
    (a &&& c) = 0 :=
  calc
    a &&& c = (a &&& b) &&& c := by rw [x]
    _ = 0 := by rw [Nat.and_assoc,y,Nat.and_zero]

end H30.Align.Check
