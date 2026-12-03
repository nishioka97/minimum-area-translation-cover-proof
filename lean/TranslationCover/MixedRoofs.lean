import TranslationCover.RoofProfiles

/-! # Affine interpolation of the middle value in a concave chord profile -/

namespace TranslationCover.LossShape

open TranslationCover.Certificate TranslationCover.Profile Set MeasureTheory

noncomputable section

theorem mixedRoof_le_profile (F : ℝ → ℝ) (l m α : ℝ)
    (hF : ConcaveOn ℝ (Icc centralC centralB) F)
    (hlc : centralC ≤ l) (hlm : l ≤ m) (hmh : m < (1 : ℝ) / 2)
    (hFc : 0 ≤ F centralC) (hFb : 0 ≤ F centralB)
    (hP : ∀ x ∈ Icc l m, F x = 1)
    (hw : (1 - α) * peakMiddle m + α = F ((1 : ℝ) / 2)) :
    ∀ x ∈ Icc centralC centralB,
      (1 - α) * centralRoof l m x + α * centralRoof l ((1 : ℝ) / 2) x ≤ F x := by
  intro x hx
  have hmb := hmh.trans half_lt_centralB
  have hbm : centralB - m ≠ 0 := sub_ne_zero.mpr hmb.ne'
  have hhm : (1 : ℝ) / 2 - m ≠ 0 := sub_ne_zero.mpr hmh.ne'
  have hbh : centralB - (1 : ℝ) / 2 ≠ 0 := sub_ne_zero.mpr half_lt_centralB.ne'
  by_cases hxm : x ≤ m
  · have he : centralRoof l ((1 : ℝ) / 2) x = centralRoof l m x := by
      simp only [centralRoof, lossRamp_zero (1 - 1 / 2) (1 - x) (by linarith),
        lossRamp_zero (1 - m) (1 - x) (by linarith)]
    rw [he]
    have hh := centralRoof_le_profile F l m hF hlc hlm hmb hFc hFb hP x hx
    nlinarith
  · have hmx : m ≤ x := (lt_of_not_ge hxm).le
    by_cases hxh : x ≤ (1 : ℝ) / 2
    · rw [centralRoof_right l m x hlm hmb hmx,
        centralRoof_middle l ((1 : ℝ) / 2) x (hlm.trans hmx) hxh]
      have hh := concave_secant_lower F m ((1 : ℝ) / 2) x
        (hF.subset (Icc_subset_Icc (hlc.trans hlm) half_lt_centralB.le) (convex_Icc _ _))
        hmh ⟨hmx, hxh⟩
      rw [hP m ⟨hlm, le_rfl⟩, mul_one] at hh
      have he : (1 - α) * ((centralB - x) / (centralB - m)) + α * 1 =
          ((1 / 2 - x) + (x - m) * F (1 / 2)) / (1 / 2 - m) := by
        rw [← hw]
        unfold peakMiddle
        generalize ((1 : ℝ) / 2) = p at hhm ⊢
        field_simp only [hbm, hhm]
        <;> ring
      rw [he]
      exact hh
    · have hhx : (1 : ℝ) / 2 ≤ x := (lt_of_not_ge hxh).le
      rw [centralRoof_right l m x hlm hmb hmx,
        centralRoof_right l ((1 : ℝ) / 2) x (hlm.trans hmh.le) half_lt_centralB hhx]
      have hh := concave_secant_lower F ((1 : ℝ) / 2) centralB x
        (hF.subset (Icc_subset_Icc centralC_lt_half.le le_rfl) (convex_Icc _ _))
        half_lt_centralB ⟨hhx, hx.2⟩
      have hp : 0 ≤ (x - 1 / 2) * F centralB / (centralB - 1 / 2) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hhx) hFb) (sub_nonneg.mpr half_lt_centralB.le)
      rw [add_div] at hh
      have he : (1 - α) * ((centralB - x) / (centralB - m)) +
          α * ((centralB - x) / (centralB - 1 / 2)) =
          (centralB - x) * F (1 / 2) / (centralB - 1 / 2) := by
        rw [← hw]
        unfold peakMiddle
        generalize ((1 : ℝ) / 2) = p at hbh ⊢
        field_simp only [hbm, hbh]
        <;> ring
      rw [he]
      linarith

theorem mixedRoof_weighted_lower (F : ℝ → ℝ) (l m α : ℝ)
    (hFc : ContinuousOn F (Icc centralC centralB))
    (hF : ConcaveOn ℝ (Icc centralC centralB) F)
    (hlc : centralC ≤ l) (hlm : l ≤ m) (hmh : m < (1 : ℝ) / 2)
    (hFc0 : 0 ≤ F centralC) (hFb0 : 0 ≤ F centralB)
    (hP : ∀ x ∈ Icc l m, F x = 1)
    (hw : (1 - α) * peakMiddle m + α = F ((1 : ℝ) / 2)) :
    (1 - α) * (centralMass - lossNormalized l - lossNormalized (1 - m)) +
      α * (centralMass - lossNormalized l - lossNormalized ((1 : ℝ) / 2)) ≤
      ∫ x in centralC..centralB, F x * centralDensity x := by
  have hcb := centralC_lt_half.le.trans half_lt_centralB.le
  have hlb := hlm.trans (hmh.trans half_lt_centralB).le
  have hi0 := central_weighted_integrable _ (continuous_centralRoof l m) centralC centralB le_rfl le_rfl hcb
  have hi1 := central_weighted_integrable _ (continuous_centralRoof l ((1 : ℝ) / 2)) centralC centralB le_rfl le_rfl hcb
  have hi : (∫ x in centralC..centralB,
      ((1 - α) * centralRoof l m x + α * centralRoof l (1 / 2) x) * centralDensity x) =
      (1 - α) * (centralMass - lossNormalized l - lossNormalized (1 - m)) +
        α * (centralMass - lossNormalized l - lossNormalized ((1 : ℝ) / 2)) := by
    simp_rw [add_mul, mul_assoc]
    rw [intervalIntegral.integral_add (hi0.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      centralRoof_integral l m hlc hlb (hlc.trans hlm) (hmh.trans half_lt_centralB).le,
      centralRoof_integral l ((1 : ℝ) / 2) hlc hlb centralC_lt_half.le half_lt_centralB.le]
    norm_num
  rw [← hi]
  apply intervalIntegral.integral_mono_on (μ := volume) hcb
    (((continuousOn_const.mul (continuous_centralRoof l m).continuousOn).add
      (continuousOn_const.mul (continuous_centralRoof l ((1 : ℝ) / 2)).continuousOn)).mul
      centralDensity_continuousOn |>.intervalIntegrable_of_Icc hcb)
    ((hFc.mul centralDensity_continuousOn).intervalIntegrable_of_Icc hcb)
  intro x hx
  exact mul_le_mul_of_nonneg_right
    (mixedRoof_le_profile F l m α hF hlc hlm hmh hFc0 hFb0 hP hw x hx)
    (density_nonneg x hx)

theorem mixed_profile_of_endpoint_tests (F : ℝ → ℝ) (l m R δ : ℝ)
    (hFc : ContinuousOn F (Icc centralC centralB))
    (hF : ConcaveOn ℝ (Icc centralC centralB) F)
    (hlc : centralC ≤ l) (hlm : l ≤ m) (hmh : m ≤ (1 : ℝ) / 2)
    (hFc0 : 0 ≤ F centralC) (hFb0 : 0 ≤ F centralB)
    (hP : ∀ x ∈ Icc l m, F x = 1) (hw1 : F ((1 : ℝ) / 2) ≤ 1)
    (ht0 : centralMass / 4 * (1 + peakMiddle m) + 3 / 5 * δ ≤
      centralMass - lossNormalized l - lossNormalized (1 - m) + R)
    (ht1 : centralMass / 2 + 3 / 5 * δ ≤
      centralMass - lossNormalized l - lossNormalized ((1 : ℝ) / 2) + R) :
    centralMass / 4 * (1 + F ((1 : ℝ) / 2)) + 3 / 5 * δ ≤
      (∫ x in centralC..centralB, F x * centralDensity x) + R := by
  rcases hmh.eq_or_lt with heq | hlt
  · subst m
    have hw : F ((1 : ℝ) / 2) = 1 := hP _ ⟨hlm, le_rfl⟩
    have hi := weighted_centralRoof_lower F l ((1 : ℝ) / 2) hFc hF hlc hlm half_lt_centralB hFc0 hFb0 hP
    norm_num only at hi
    rw [hw]
    linarith
  have hmb := hlt.trans half_lt_centralB
  have hw0 : peakMiddle m ≤ F ((1 : ℝ) / 2) := by
    exact concave_falling_chord F m centralB ((1 : ℝ) / 2)
      (hF.subset (Icc_subset_Icc (hlc.trans hlm) le_rfl) (convex_Icc _ _))
      hmb ⟨hlt.le, half_lt_centralB.le⟩ (hP m ⟨hlm, le_rfl⟩) hFb0
  have hwlt : peakMiddle m < 1 := by
    unfold peakMiddle
    exact (div_lt_one (by linarith)).mpr (by linarith)
  let α : ℝ := (F (1 / 2) - peakMiddle m) / (1 - peakMiddle m)
  have hden : 0 < 1 - peakMiddle m := by linarith
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hw0) hden.le
  have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hw : (1 - α) * peakMiddle m + α = F ((1 : ℝ) / 2) := by
    dsimp [α]
    field_simp [hden.ne']
    <;> ring
  have hi := mixedRoof_weighted_lower F l m α hFc hF hlc hlm hlt hFc0 hFb0 hP hw
  have h0 := mul_le_mul_of_nonneg_left ht0 (sub_nonneg.mpr hα1)
  have h1 := mul_le_mul_of_nonneg_left ht1 hα0
  rw [← hw]
  nlinarith [h0, h1]

end

end TranslationCover.LossShape
