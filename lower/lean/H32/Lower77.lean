module

public import H32.Affine
public import H32.Q77

@[expose] public section

/-! A real planar realization with 77 distinct halving lines. The integer checks
are in H32.Q77. The embedding and the ordered-pair computation adapt the
H30.Lower70 and H30.Geometry arguments of the shared Lean 4.37 port. -/

namespace H32
open H30 Finset
noncomputable section
open scoped Classical

namespace Witness77

def embed (a : ZPoint) : Point := (a.1, a.2)

theorem embed_injective : Function.Injective embed := by
  intro a b h
  exact Prod.ext (Int.cast_injective (congrArg Prod.fst h : (a.1 : ℝ) = b.1))
    (Int.cast_injective (congrArg Prod.snd h : (a.2 : ℝ) = b.2))

theorem det_embed (a b c : ZPoint) :
    det (embed a) (embed b) (embed c) = (area a b c : ℝ) := by
  simp only [det, embed, area, Int.cast_sub, Int.cast_mul]

def points : Finset Point := Q.toFinset.image embed

theorem card_points : points.card = 32 := by
  rw [points, card_image_of_injective _ embed_injective, List.toFinset_card_of_nodup distinct]
  rfl

theorem general_position : GeneralPosition points := by
  intro x hx y hy z hz hxy hxz hyz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
  have hab : a ≠ b := fun h => hxy (congrArg embed h)
  have hca : c ≠ a := fun h => hxz (congrArg embed h.symm)
  have hcb : c ≠ b := fun h => hyz (congrArg embed h.symm)
  have triple := area_ne_zero a b c (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
    (List.mem_toFinset.mp hc) hab hca hcb
  rw [det_embed]
  exact_mod_cast triple

private theorem filter_count (p : Point → Prop) [DecidablePred p] (q : ZPoint → Bool)
    (eq : ∀ a, p (embed a) ↔ q a = true) :
    (points.filter p).card = (Q.filter q).length := by
  rw [points, filter_image, card_image_of_injective _ embed_injective,
    ← List.toFinset_card_of_nodup (distinct.filter q)]
  congr 1
  ext a
  simp only [mem_filter, List.mem_toFinset, List.mem_filter, eq]

theorem positive_eq (a b : ZPoint) :
    positive points (embed a) (embed b) = left a b := by
  apply filter_count
  intro c
  simp only [det_embed, decide_eq_true_eq, Int.cast_pos]

theorem degree_eq (a : ZPoint) :
    (points.filter (Balanced points (embed a))).card = degree a := by
  apply filter_count
  intro b
  simp only [Balanced, ← flip_positive points (embed a) (embed b), positive_eq,
    halves, Bool.and_eq_true, beq_iff_eq]

theorem ordered_balanced (s : Finset Point) :
    (s.offDiag.filter (fun p => Balanced s p.1 p.2)).card =
    ∑ a ∈ s, (s.filter (Balanced s a)).card := by
  let D := s.offDiag.filter (fun p => Balanced s p.1 p.2)
  have map : Set.MapsTo Prod.fst (↑D : Set (Point × Point)) (↑s : Set Point) :=
    fun _ h => (mem_offDiag.mp (mem_filter.mp h).1).1
  refine (card_eq_sum_card_fiberwise map).trans (sum_congr rfl ?_)
  intro a ha
  apply card_nbij' Prod.snd (fun b => (a,b))
  · rintro ⟨x,y⟩ hp
    obtain ⟨hd,he⟩ := mem_filter.mp hp
    obtain ⟨hf,hb⟩ := mem_filter.mp hd
    change x = a at he
    subst x
    exact mem_filter.mpr ⟨(mem_offDiag.mp hf).2.1,hb⟩
  · intro b hb
    obtain ⟨hy,h⟩ := mem_filter.mp hb
    have ne : a ≠ b := by rintro rfl; simp [Balanced, positive] at h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hy,ne⟩,h⟩,rfl⟩
  · rintro ⟨x,y⟩ hp
    have he : x = a := (mem_filter.mp hp).2
    rw [he]
  · exact fun _ _ => rfl


theorem line_count : (lines points).card = 77 := by
  have ordered : (∑ a ∈ points, (points.filter (Balanced points a)).card) = 154 := by
    change (∑ a ∈ Q.toFinset.image embed, (points.filter (Balanced points a)).card) = 154
    rw [sum_image embed_injective.injOn]
    simp only [degree_eq]
    rw [List.sum_toFinset degree distinct, count]
  obtain ⟨f⟩ := shear_exists points
  let w := (f.schedule general_position).word
  have h := w.double_forward (Balanced points) (balanced_symm points)
  rw [ordered_balanced, ordered] at h
  rw [oriented_count general_position w]
  omega

end Witness77

theorem halving_lines_32_lower77 :
    ∃ s : Finset (ℝ × ℝ), s.card = 32 ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
        (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) ≠ 0) ∧
      ∃ lines : Finset (Set (ℝ × ℝ)), lines.card = 77 ∧
        ∀ ℓ : Set (ℝ × ℝ), ℓ ∈ lines ↔
          ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
          ℓ = {p | A*p.1 + B*p.2 + C = 0} ∧
          (s.filter fun p => 0 < A*p.1 + B*p.2 + C).card = 15 ∧
          (s.filter fun p => A*p.1 + B*p.2 + C < 0).card = 15 := by
  exact ⟨Witness77.points, Witness77.card_points, Witness77.general_position, lines Witness77.points,
    Witness77.line_count, fun _ => (mem_affineSet Witness77.card_points).symm⟩

end
end H32
