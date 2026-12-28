module

public import H30.Affine

@[expose] public section

/-! Adapted from H30.Geometry and H30.Lines. The count of unoriented
geometric lines equals the number of balanced pairs in *any* initial
order. The shear schedule then identifies this count with gate 16. -/
namespace H32
open H30 Finset
noncomputable section
open scoped Classical

def Balanced (s : Finset Point) (a b : Point) : Prop :=
  positive s a b = 15 ∧ negative s a b = 15

instance (s : Finset Point) (a b : Point) : Decidable (Balanced s a b) :=
  by unfold Balanced; infer_instance

theorem balanced_symm (s : Finset Point) (a b : Point) :
    Balanced s a b ↔ Balanced s b a := by
  unfold Balanced
  rw [← flip_positive s a b, ← flip_positive s b a, and_comm]

def lines (s : Finset Point) : Finset (Set Point) :=
  (s.offDiag.filter fun p => Balanced s p.1 p.2).image fun p => through p.1 p.2

variable {s : Finset Point} {ℓ : Set Point}

theorem mem_lines :
    ℓ ∈ lines s ↔ ∃ a ∈ s, ∃ b ∈ s,
      a ≠ b ∧ ℓ = through a b ∧ positive s a b = 15 ∧ negative s a b = 15 := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,m,e⟩ := mem_image.mp h
    obtain ⟨d,hb⟩ := mem_filter.mp m
    obtain ⟨x,y,ne⟩ := mem_offDiag.mp d
    exact ⟨a,x,b,y,ne,e.symm,hb⟩
  · rintro ⟨a,ha,b,hb,ne,rfl,pos,neg⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,ne⟩,pos,neg⟩,rfl⟩

theorem oriented_count (gp : GeneralPosition s) (w : Sweep s) :
    (lines s).card = (w.forwardPairs (Balanced s)).card := by
  symm
  apply card_bij (fun p _ => through p.1 p.2)
  · rintro ⟨a,b⟩ m
    obtain ⟨ab,sep⟩ := w.mem_forward.mp m
    obtain ⟨ha,hb⟩ := w.domain ab
    exact mem_lines.mpr ⟨a,ha,b,hb,w.ne ab,rfl,sep⟩
  · rintro ⟨a,b⟩ m ⟨c,d⟩ n eq
    change through a b = through c d at eq
    obtain ⟨ab,_⟩ := w.mem_forward.mp m
    obtain ⟨cd,_⟩ := w.mem_forward.mp n
    change w.R 0 a b at ab
    change w.R 0 c d at cd
    obtain ⟨ha,hb⟩ := w.domain ab
    obtain ⟨hc,hd⟩ := w.domain cd
    have ne := w.ne ab
    have l : c = a ∨ c = b :=
      (gp.through_iff ha hb ne hc).mp (eq.symm ▸ (show c ∈ through c d from det_self_left _ _))
    have r : d = a ∨ d = b :=
      (gp.through_iff ha hb ne hd).mp (eq.symm ▸ (show d ∈ through c d from det_self_right _ _))
    rcases l with rfl|rfl <;> rcases r with rfl|rfl
    · exact (w.ne cd rfl).elim
    · rfl
    · exact (w.asymm ab cd).elim
    · exact (w.ne cd rfl).elim
  · intro ℓ h
    obtain ⟨a,ha,b,hb,ne,rfl,sep⟩ := mem_lines.mp h
    rcases w.total 0 ha hb ne with first|second
    · exact ⟨(a,b),w.mem_forward.mpr ⟨first,sep⟩,rfl⟩
    · exact ⟨(b,a),w.mem_forward.mpr ⟨second,(balanced_symm s a b).mp sep⟩,through_flip a b⟩

theorem classify (f : Shear s) (gp : GeneralPosition s) (n : s.card = 32) {t : Nat} {a b : Point}
    (ht : t < (f.schedule gp).word.L) (st : (f.schedule gp).word.step t a b) :
    Balanced s a b ↔ (f.schedule gp).word.rank t b = 16 := by
  obtain ⟨ab,eq⟩ := ((f.schedule gp).switch_first ht).mp st
  change f.Base a b at ab
  change f.time a b = t at eq
  have sum := partition_sides gp ab.1 ab.2.1 (f.base_ne ab)
  have rank := f.rank_of_meeting gp ab
  rw [eq] at rank
  rw [((f.schedule gp).word.exchange st).1, rank]
  unfold Balanced
  omega

theorem real_to_word (s : Finset Point) (n : s.card = 32) (gp : GeneralPosition s) :
    ∃ w : Sweep s, (lines s).card = w.count (fun g => g = 16) := by
  obtain ⟨f⟩ := shear_exists s
  let w := (f.schedule gp).word
  refine ⟨w,(oriented_count gp w).trans ?_⟩
  exact w.count_pairs (Balanced s) _ (fun ht st => classify f gp n ht st)

end
end H32
