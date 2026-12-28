module

public import Sharp.AlignFast

@[expose] public section

/-! Reduction of the packed descriptor checks to the direct checker.
The hint tables are arbitrary functions. Only their verified entries
can be used by this argument. -/
namespace H30.Align.Check
open H28.Finite.Bytes

private theorem strip (w d k : Nat) (h : (2097151 >>> d &&& k) = k) :
    (tag w >>> d &&& k) = (w >>> d &&& k) := by
  rw [tag,Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow,← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow,Nat.and_assoc,h]

theorem frame_strip (w : Nat) : frame (tag w) = frame w := by
  have lo : (tag w &&& 15) = (w &&& 15) := strip w 0 15 rfl
  rw [frame,lo,strip w 4 15 rfl,strip w 8 15 rfl,strip w 12 3 rfl,strip w 14 3 rfl,
    strip w 16 3 rfl,strip w 18 3 rfl,strip w 20 1 rfl]
  rfl

theorem frame_same {w s : Nat} (h : tag w = tag s) : frame w = frame s := by
  rw [← frame_strip w,h,frame_strip]

theorem clear_tag (w : Nat) :
    lowBit (tag w) = 0 ∧ freeBit (tag w) = 0 ∧ gainBit (tag w) = 0 ∧ cellBits (tag w) = 0 := by
  have small : tag w ≤ 2097151 := Nat.and_le_right
  have a : tag w >>> 21 = 0 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (by omega)]
  have h (d : Nat) : tag w >>> (21+d) = 0 := by rw [Nat.shiftRight_add,a,Nat.zero_shiftRight]
  have b : tag w >>> 22 = 0 := h 1
  have c : tag w >>> 23 = 0 := h 2
  have d : tag w >>> 24 = 0 := h 3
  simp only [lowBit,freeBit,gainBit,cellBits,a,b,c,d,Nat.zero_and,and_self]

theorem slot_bound (e : Edge) : slot e < 9 := by
  unfold slot
  split <;> cases e.l <;> cases e.r <;> decide

theorem beats_self (p : Nat) : beats p p 0 = true := by simp [beats,leB]

variable {b : Bundle} {i s w : Nat}

theorem fast_edge (idx : i < b.book.size) (wc : w = b.book.row i)
    (key : tag w = tag s) (e : Edge)
    (static : staticEdge b s e = true)
    (dynamic : fastMove b.book i w s (slot e) = true) :
    move b.book w e = true := by
  have same := frame_same key
  simp only [move, Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i readable
    obtain ⟨⟨legal,low⟩,ticket⟩ := readable
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    unfold target
    rw [same] at legal
    simp only [staticEdge,legal,ite_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne]
      at static
    obtain ⟨⟨⟨⟨⟨live,dest⟩,l⟩,z⟩,g⟩,m⟩ := static
    simp only [fastMove,force_eq,beq_iff_eq,live,ite_false] at dynamic
    by_cases self : desc s (slot e) = tag w
    · rw [ite_eq_left self,beq_iff_eq] at dynamic
      rw [self,frame_strip] at dest
      rw [self,(clear_tag w).1] at l
      rw [self,(clear_tag w).2.1] at z
      rw [self,(clear_tag w).2.2.1] at g
      rw [self,(clear_tag w).2.2.2] at m
      rw [dynamic,← wc,same,← l,← z,← g,← m]
      exact ⟨⟨⟨⟨⟨⟨idx,same.symm.trans dest⟩,rfl⟩,rfl⟩,beq_iff_eq.mpr (Nat.and_self _)⟩,
        Nat.and_zero _⟩,beats_self _⟩
    · rw [ite_eq_right self] at dynamic
      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,l,z,low,ticket,and_self,ite_true,
        beq_iff_eq,g,m] at dynamic
      obtain ⟨⟨⟨⟨⟨⟨n,k⟩,pl⟩,pl'⟩,wt⟩,no⟩,pay⟩ := dynamic
      rw [same]
      exact ⟨⟨⟨⟨⟨⟨n,(frame_same k).trans dest⟩,pl⟩,pl'⟩,wt⟩,no⟩,pay⟩
  · rfl

theorem fast_sound (static : Seg (staticTest b) 0 b.count)
    (dynamic : Seg (fastTest b) 0 b.book.size) : Certified b.book := by
  intro i hi
  have m := dynamic i (Nat.zero_le _) hi
  simp only [fastTest,force_eq,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at m
  obtain ⟨⟨⟨id,tagged⟩,last⟩,steps⟩ := m
  have a := static _ (Nat.zero_le _) id
  simp only [staticTest,force_eq,← frame_same tagged] at a
  refine Bool.and_eq_true_iff.mpr ⟨last,List.all_eq_true.mpr ?_⟩
  intro e h
  exact fast_edge hi rfl tagged e (List.all_eq_true.mp a e h)
    (List.all_eq_true.mp steps (slot e) (List.mem_range.mpr (slot_bound e)))

end H30.Align.Check
