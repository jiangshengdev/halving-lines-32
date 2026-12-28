module

public import H30.Affine
public import H30.HenrikssonQ

@[expose] public section

/-!
# A 30-point set attaining 70 halving lines

We use Adam Henriksson's configuration Q (see `H30.HenrikssonQ` for the source
and integer checks). The two transfers below preserve the determinant and the
cardinality of each filter. The existing `line_count` and `mem_affineLines`
then identify the exact number of distinct affine zero sets.
-/

namespace H30
open Finset
noncomputable section
open scoped Classical

namespace Henriksson

def embed (a : ZPoint) : Point := (a.1, a.2)

theorem embed_injective : Function.Injective embed := by
  intro a b h
  exact Prod.ext (Int.cast_injective (congrArg Prod.fst h : (a.1 : ℝ) = b.1))
    (Int.cast_injective (congrArg Prod.snd h : (a.2 : ℝ) = b.2))

theorem det_embed (a b c : ZPoint) :
    det (embed a) (embed b) (embed c) = (area a b c : ℝ) := by
  simp only [det, embed, area, Int.cast_sub, Int.cast_mul]

def points : Finset Point := Q.toFinset.image embed

theorem card_points : points.card = 30 := by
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
    (points.filter (Bisects points (embed a))).card = degree a := by
  apply filter_count
  intro b
  simp only [Bisects, ← flip_positive points (embed a) (embed b), positive_eq,
    halves, Bool.and_eq_true, beq_iff_eq]

theorem halving_count : halvingCount points = 70 := by
  unfold halvingCount
  have ordered : (∑ a ∈ points, (points.filter (Bisects points a)).card) = 140 := by
    change (∑ a ∈ Q.toFinset.image embed, (points.filter (Bisects points a)).card) = 140
    rw [sum_image embed_injective.injOn]
    simp only [degree_eq]
    rw [List.sum_toFinset degree distinct, count]
  rw [ordered]

theorem lines : (halvingLines points).card = 70 :=
  (line_count points general_position).trans halving_count

end Henriksson

theorem lower70 : 70 ∈ LinePossible :=
  ⟨Henriksson.points, Henriksson.card_points, Henriksson.general_position, Henriksson.lines⟩

/-- The affine formulation matches `H30.halving_lines_30`, with an explicit
existence claim and equality for this configuration. -/
theorem halving_lines_30_lower :
    ∃ s : Finset (ℝ × ℝ), s.card = 30 ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
        (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) ≠ 0) ∧
      ∃ lines : Finset (Set (ℝ × ℝ)), lines.card = 70 ∧
        ∀ ℓ : Set (ℝ × ℝ), ℓ ∈ lines ↔
          ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
          ℓ = {p | A*p.1 + B*p.2 + C = 0} ∧
          (s.filter fun p => 0 < A*p.1 + B*p.2 + C).card = 14 ∧
          (s.filter fun p => A*p.1 + B*p.2 + C < 0).card = 14 := by
  obtain ⟨s, n, gp, h⟩ := lower70
  exact ⟨s, n, gp, halvingLines s, h, fun _ => (mem_affineLines n).symm⟩

end
end H30
