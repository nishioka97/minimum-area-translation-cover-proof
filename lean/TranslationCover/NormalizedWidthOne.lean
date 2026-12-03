import TranslationCover.SectionArea
import TranslationCover.TargetGeometry

/-!
# The sharp lower bound for a width-one section body

The hypotheses here concern actual compact convex section bodies and their
translation covering property. The paired inequalities are proved from four
explicit points of diameter one. The conclusion concerns Euclidean Lebesgue
area. No section inequality or area identity is taken as an axiom.
-/

noncomputable section

open Set MeasureTheory

namespace TranslationCover

open WidthOne

theorem cover_section_left_pair {f g : ℝ → ℝ}
    (hK : IsTranslationCover (sectionBody f g 1)) (t : ℝ) (ht : t ∈ Icc 0 angle) :
    2 * Real.cos t ≤
      (f (leftAbscissa t) + g (leftAbscissa t)) +
      (f (centerAbscissa t) + g (centerAbscissa t)) := by
  simpa using paired_sections_of_target hK (fourPointTarget_unitDiameter t ht)
    (targetX_mem t) (targetT_mem t) (targetX_zero t) (targetT_zero t)
    (targetP_mem t) (targetQ_mem t)

theorem cover_section_right_pair {f g : ℝ → ℝ}
    (hK : IsTranslationCover (sectionBody f g 1)) (t : ℝ) (ht : t ∈ Icc 0 angle) :
    2 * Real.cos t ≤
      (f (1 - leftAbscissa t) + g (1 - leftAbscissa t)) +
      (f (1 - centerAbscissa t) + g (1 - centerAbscissa t)) := by
  simpa using paired_reflected_sections_of_target hK (fourPointTarget_unitDiameter t ht)
    (targetX_mem t) (targetT_mem t) (targetX_zero t) (targetT_zero t)
    (targetP_mem t) (targetQ_mem t)

/-- The sharp width-one area lower bound in a normalized section representation. -/
theorem normalized_width_one_lower_bound {f g : ℝ → ℝ}
    (hc : IsCompact (sectionBody f g 1))
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfc : ConcaveOn ℝ (Icc 0 1) f) (hgc : ConcaveOn ℝ (Icc 0 1) g)
    (hn : ∀ x ∈ Icc 0 1, 0 ≤ f x + g x)
    (hK : IsTranslationCover (sectionBody f g 1)) :
    optimalArea ≤ area (sectionBody f g 1) := by
  have hleft := cover_section_left_pair hK
  have hright := cover_section_right_pair hK
  have hbound := concave_paired_section_lower_bound (fun x => f x + g x)
    (hf.add hg) (hfc.add hgc) hleft hright
  exact hbound.trans (section_integral_le_area (by norm_num) hf hg hn hc)

/-- Equality of the area forces the middle section to have length one. -/
theorem normalized_width_one_middle_eq_one {f g : ℝ → ℝ}
    (hc : IsCompact (sectionBody f g 1))
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfc : ConcaveOn ℝ (Icc 0 1) f) (hgc : ConcaveOn ℝ (Icc 0 1) g)
    (hn : ∀ x ∈ Icc 0 1, 0 ≤ f x + g x)
    (hK : IsTranslationCover (sectionBody f g 1))
    (heq : area (sectionBody f g 1) = optimalArea) :
    f (1 / 2) + g (1 / 2) = 1 := by
  have hleft := cover_section_left_pair hK
  have hright := cover_section_right_pair hK
  have hbound := concave_paired_section_lower_bound (fun x => f x + g x)
    (hf.add hg) (hfc.add hgc) hleft hright
  have hupper := section_integral_le_area (by norm_num) hf hg hn hc
  have hi : (∫ x in (0 : ℝ)..1, f x + g x) = targetArea := by
    apply le_antisymm
    · exact hupper.trans_eq heq
    · exact hbound
  exact concave_middle_eq_one_of_integral_eq (fun x => f x + g x)
    (hf.add hg) (hfc.add hgc) hleft hright hi

end TranslationCover
