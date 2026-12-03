import TranslationCover.CentralNormalization
import TranslationCover.CentralSurplus

/-! # The central inequalities from actual paired sections and a plateau -/

namespace TranslationCover.CentralAnalysis

open TranslationCover.Certificate TranslationCover.Profile TranslationCover.LossShape
  TranslationCover.WidthOne Set MeasureTheory

noncomputable section

theorem uniform_central_of_paired_plateau (U : ℝ → ℝ) (m δ h : ℝ)
    (hUcont : ContinuousOn U (Icc (0 : ℝ) 1))
    (hUconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) U)
    (hδ0 : 0 ≤ δ) (hδmax : δ ≤ (3 : ℝ) / 10) (hh : 0 < h)
    (hm0 : 0 ≤ m) (hmupper : m ≤ (1 + δ) / 2)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, U x ≤ 1 + h)
    (hP : ∀ x ∈ Icc (max 0 (m - δ)) m, U x = 1 + h)
    (hleft : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t)) :
    (29 / 125 + 3 / 10 * δ) * h ≤ (∫ x in (0 : ℝ)..1, U x) - targetArea := by
  let F := normalizedProfile U h
  have hFc : Continuous F := continuous_normalizedProfile U hUcont h
  have hFconc : ConcaveOn ℝ (Icc (0 : ℝ) centralB) F :=
    (normalizedProfile_concave U hUconc h hh.le).subset
      (Icc_subset_Icc le_rfl centralB_lt_one.le) (convex_Icc _ _)
  have hFn := normalizedProfile_central_nonneg U h hh hUconc hleft hright
  have hFP := normalizedProfile_plateau U m δ h hh.ne' hmupper (by linarith) hP
  have hpair := normalized_left_pair_nonneg U h hh hleft
  have hmb : m ≤ centralB := by
    have hb := centralB_bracket.1
    norm_num [bLower] at hb
    linarith
  apply uniform_central_from_profile F hFc.continuousOn hFconc m δ (leftAngularSurplus F h) h
    ((∫ x in (0 : ℝ)..1, U x) - targetArea) hm0 hmb hδ0 hδmax hh.le
    (hFn centralC ⟨le_rfl, centralC_lt_half.le.trans half_lt_centralB.le⟩)
    (hFn centralB ⟨centralC_lt_half.le.trans half_lt_centralB.le, le_rfl⟩) hFP
  · intro hmc
    exact leftAngularSurplus_left_lower F hFc m δ h hh hm0 hmc hδ0 hFconc hFn hFP hpair
  · intro hcm
    exact leftAngularSurplus_inside_lower F hFc m δ h hh hcm hFn hFP hpair
  · exact normalized_retained_surplus U hUcont h hh hright

theorem mixed_central_of_paired_plateau (U : ℝ → ℝ) (m δ h : ℝ)
    (hUcont : ContinuousOn U (Icc (0 : ℝ) 1))
    (hUconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) U)
    (hδ0 : 0 ≤ δ) (hδmax : δ ≤ (1 : ℝ) / 6) (hh : 0 < h)
    (hm0 : 0 ≤ m) (hmupper : m ≤ (1 + δ) / 2)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, U x ≤ 1 + h)
    (hP : ∀ x ∈ Icc (max 0 (m - δ)) m, U x = 1 + h)
    (hleft : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t)) :
    (29 / 250 + 3 / 5 * δ) * h + 29 / 250 * (U (1 / 2) - 1) ≤
      (∫ x in (0 : ℝ)..1, U x) - targetArea := by
  let F := normalizedProfile U h
  have hFc : Continuous F := continuous_normalizedProfile U hUcont h
  have hFconc : ConcaveOn ℝ (Icc (0 : ℝ) centralB) F :=
    (normalizedProfile_concave U hUconc h hh.le).subset
      (Icc_subset_Icc le_rfl centralB_lt_one.le) (convex_Icc _ _)
  have hFn := normalizedProfile_central_nonneg U h hh hUconc hleft hright
  have hFP := normalizedProfile_plateau U m δ h hh.ne' hmupper (by linarith) hP
  have hpair := normalized_left_pair_nonneg U h hh hleft
  have hw := normalizedProfile_le_one U h hh hmax (1 / 2) (by norm_num)
  have hT : U (1 / 2) - 1 = h * F (1 / 2) := by
    have he := normalizedProfile_reconstruct U h (1 / 2) hh.ne' (by norm_num)
    linarith
  apply mixed_central_from_profile F hFc.continuousOn hFconc m δ (leftAngularSurplus F h)
    h (U (1 / 2)) ((∫ x in (0 : ℝ)..1, U x) - targetArea) hm0 hmupper hδ0 hδmax hh.le
    (hFn centralC ⟨le_rfl, centralC_lt_half.le.trans half_lt_centralB.le⟩)
    (hFn centralB ⟨centralC_lt_half.le.trans half_lt_centralB.le, le_rfl⟩) hw hT hFP
    (leftAngularSurplus_nonneg F h hpair)
  · intro hmc
    exact leftAngularSurplus_left_lower F hFc m δ h hh hm0 hmc hδ0 hFconc hFn hFP hpair
  · intro hcm
    exact leftAngularSurplus_inside_lower F hFc m δ h hh hcm hFn hFP hpair
  · exact normalized_retained_surplus U hUcont h hh hright

end

end TranslationCover.CentralAnalysis
