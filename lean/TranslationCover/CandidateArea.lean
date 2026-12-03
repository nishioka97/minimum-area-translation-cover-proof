import TranslationCover.CandidateShape
import TranslationCover.SectionArea

/-! # Exact area of the explicit candidate -/

noncomputable section
open Set Real MeasureTheory

namespace TranslationCover

lemma candidateUpper_central {x : ℝ} (hx : x ∈ Icc candidateC candidateB) :
    candidateUpper x = 1 := by
  rw [candidateUpper_eq_arc_clamp]
  have hother : 1 - x ≤ candidateB := by dsimp [candidateC] at hx; linarith [hx.1]
  rw [candidateClamp, max_eq_left (max_le hx.2 hother), candidateArc_at_B]

lemma candidateUpper_leftAbscissa (t : ℝ) (ht : t ∈ Icc 0 WidthOne.angle) :
    candidateUpper (WidthOne.leftAbscissa t) = Real.cos t := by
  have hz : WidthOne.leftAbscissa t ≤ candidateC := (WidthOne.leftAbscissa_mem t ht).2
  rw [candidateUpper, if_pos hz]
  have hx : 1 - WidthOne.leftAbscissa t = Real.cos (WidthOne.angle - t) := by
    dsimp [WidthOne.leftAbscissa]
    ring
  rw [hx]
  have hs : 0 ≤ Real.sin (WidthOne.angle - t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
      (by unfold WidthOne.angle; linarith [ht.1, Real.pi_pos])
  have hsq : 1 - Real.cos (WidthOne.angle - t)^2 = Real.sin (WidthOne.angle - t)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq (WidthOne.angle - t)]
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg hs]
  have hcos := Real.cos_sub WidthOne.angle (WidthOne.angle - t)
  have he : WidthOne.angle - (WidthOne.angle - t) = t := by ring
  rw [he, WidthOne.cos_angle, WidthOne.sin_angle] at hcos
  dsimp [candidateB]
  nlinarith

lemma candidateUpper_centerAbscissa (t : ℝ) (ht : t ∈ Icc 0 WidthOne.angle) :
    candidateUpper (WidthOne.centerAbscissa t) = 1 := by
  apply candidateUpper_central
  have hs := WidthOne.centerAbscissa_mem t ht
  exact ⟨hs.1, hs.2.trans candidateB_bounds.1.le⟩

theorem candidate_section_integral :
    (∫ x in (0 : ℝ)..1, (2 * candidateUpper x - 1)) = optimalArea := by
  let W : ℝ → ℝ := fun x => 2 * candidateUpper x - 1
  have hW : Continuous W := (continuous_const.mul candidateUpper_continuous).sub continuous_const
  change (∫ x in (0 : ℝ)..1, W x) = WidthOne.targetArea
  rw [WidthOne.section_integral_identity W hW, ← WidthOne.baseline_integral]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le WidthOne.angle_nonneg] at ht
  have hz := candidateUpper_leftAbscissa t ht
  have hs := candidateUpper_centerAbscissa t ht
  dsimp [W]
  simp only [candidateUpper_symm, hz, hs]
  ring

/-- Closed vertical sections and open vertical sections have the same area;
this gives the exact Fubini identity in Euclidean coordinates. -/
theorem section_area_eq_integral_of_continuous {f g : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x ∈ Icc 0 L, 0 ≤ f x + g x) :
    area (sectionBody f g L) = ∫ x in (0 : ℝ)..L, f x + g x := by
  let Rcc : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (0 : ℝ) L ∧ p.2 ∈ Icc (-g p.1) (f p.1)}
  let Roo : Set (ℝ × ℝ) := regionBetween (fun x => -g x) f (Icc (0 : ℝ) L)
  have hmcc : MeasurableSet Rcc := measurableSet_region_between_cc hg.neg.measurable hf.measurable
    measurableSet_Icc
  have hmoo : MeasurableSet Roo := measurableSet_regionBetween hg.neg.measurable hf.measurable
    measurableSet_Icc
  have hsame : (volume.prod volume) Rcc = (volume.prod volume) Roo := by
    rw [Measure.prod_apply hmcc, Measure.prod_apply hmoo]
    apply lintegral_congr
    intro x
    change volume {a : ℝ | x ∈ Icc (0 : ℝ) L ∧ a ∈ Icc (-g x) (f x)} =
      volume {a : ℝ | x ∈ Icc (0 : ℝ) L ∧ a ∈ Ioo (-g x) (f x)}
    by_cases hx : x ∈ Icc (0 : ℝ) L
    · simp only [hx, true_and, Set.setOf_mem_eq, Real.volume_Icc, Real.volume_Ioo]
    · simp only [hx, false_and, setOf_false, measure_empty]
  have hcoord : coordinates ⁻¹' Rcc = sectionBody f g L := by
    ext p
    simp [Rcc, sectionBody, and_assoc]
  have hi : (volume.prod volume) Roo =
      ENNReal.ofReal (∫ x in Icc (0 : ℝ) L, f x + g x) := by
    have h := volume_regionBetween_eq_integral
      (μ := (volume : Measure ℝ)) (f := fun x => -g x) (g := f)
      (hg.neg.continuousOn.integrableOn_Icc) hf.continuousOn.integrableOn_Icc measurableSet_Icc
      (fun x hx => by dsimp; linarith [hfg x hx])
    simpa only [Roo, Pi.sub_apply, sub_neg_eq_add] using h
  have hvol : volume (sectionBody f g L) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..L, f x + g x) := by
    rw [← hcoord, coordinates_measurePreserving.measure_preimage_equiv]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL] at hi
    exact hsame.trans hi
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L, f x + g x :=
    intervalIntegral.integral_nonneg hL hfg
  rw [area, hvol, ENNReal.toReal_ofReal hnonneg]

/-- The area of the coordinate-defined truncated square is exactly the claimed constant. -/
theorem truncatedSquare_area : area truncatedSquare = optimalArea := by
  change area (sectionBody candidateUpper (fun x => candidateUpper x - 1) 1) = optimalArea
  rw [section_area_eq_integral_of_continuous (by norm_num) candidateUpper_continuous
    (candidateUpper_continuous.sub continuous_const) (by
      intro x hx
      have hb := (candidateUpper_bounds hx).1
      linarith [candidateB_bounds.1])]
  convert candidate_section_integral using 1
  apply intervalIntegral.integral_congr
  intro x _
  ring

end TranslationCover
