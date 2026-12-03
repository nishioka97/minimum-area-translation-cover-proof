import TranslationCover.CentralDensitySubstitution
import TranslationCover.MixedProfile

/-! # Normalizing an actual paired section function -/

namespace TranslationCover.CentralAnalysis

open TranslationCover.Certificate TranslationCover.Profile TranslationCover.LossShape
  TranslationCover.WidthOne Set MeasureTheory

noncomputable section

def unitExtension (U : ℝ → ℝ) (x : ℝ) : ℝ := U (max 0 (min 1 x))

theorem unitExtension_agrees (U : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unitExtension U x = U x := by
  simp only [unitExtension, min_eq_right hx.2, max_eq_right hx.1]

theorem continuous_unitExtension (U : ℝ → ℝ) (hU : ContinuousOn U (Icc (0 : ℝ) 1)) :
    Continuous (unitExtension U) :=
  hU.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)

def normalizedProfile (U : ℝ → ℝ) (h x : ℝ) : ℝ := (unitExtension U x - 1) / h

@[fun_prop] theorem continuous_normalizedProfile (U : ℝ → ℝ)
    (hU : ContinuousOn U (Icc (0 : ℝ) 1)) (h : ℝ) : Continuous (normalizedProfile U h) :=
  ((continuous_unitExtension U hU).sub continuous_const).div_const h

theorem normalizedProfile_eq (U : ℝ → ℝ) (h x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    normalizedProfile U h x = (U x - 1) / h := by
  rw [normalizedProfile, unitExtension_agrees U hx]

theorem normalizedProfile_reconstruct (U : ℝ → ℝ) (h x : ℝ) (hh : h ≠ 0)
    (hx : x ∈ Icc (0 : ℝ) 1) : 1 + h * normalizedProfile U h x = U x := by
  rw [normalizedProfile_eq U h x hx]
  field_simp
  <;> ring

theorem normalizedProfile_concave (U : ℝ → ℝ)
    (hU : ConcaveOn ℝ (Icc (0 : ℝ) 1) U) (h : ℝ) (hh : 0 ≤ h) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (normalizedProfile U h) := by
  have hc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => (U x - 1) / h) := by
    simpa only [Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      ConcaveOn.smul (inv_nonneg.mpr hh) (hU.sub (convexOn_const (1 : ℝ) (convex_Icc _ _)))
  apply hc.congr
  intro x hx
  exact (normalizedProfile_eq U h x hx).symm

theorem normalizedProfile_le_one (U : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, U x ≤ 1 + h) :
    ∀ x ∈ Icc (0 : ℝ) 1, normalizedProfile U h x ≤ 1 := by
  intro x hx
  rw [normalizedProfile_eq U h x hx]
  apply (div_le_one hh).mpr
  linarith [hmax x hx]

theorem centralB_lt_one : centralB < 1 := by
  have hb := centralB_bracket.2
  norm_num [bUpper] at hb
  linarith

theorem normalizedProfile_central_nonneg (U : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (hU : ConcaveOn ℝ (Icc (0 : ℝ) 1) U)
    (hleft : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t)) :
    ∀ x ∈ Icc centralC centralB, 0 ≤ normalizedProfile U h x := by
  intro x hx
  rw [normalizedProfile_eq U h x ⟨centralC_pos.le.trans hx.1, hx.2.trans centralB_lt_one.le⟩]
  apply div_nonneg _ hh.le
  have hc := central_bound_of_concave hU hleft hright x hx
  linarith

theorem normalizedProfile_plateau (U : ℝ → ℝ) (m δ h : ℝ) (hh : h ≠ 0)
    (hm : m ≤ (1 + δ) / 2) (hδ : δ ≤ 1)
    (hP : ∀ x ∈ Icc (max 0 (m - δ)) m, U x = 1 + h) :
    ∀ x ∈ Icc (max 0 (m - δ)) m, normalizedProfile U h x = 1 := by
  intro x hx
  have hx01 : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(le_max_left _ _).trans hx.1, by linarith [hx.2]⟩
  rw [normalizedProfile_eq U h x hx01, hP x hx]
  field_simp
  <;> ring

theorem normalized_left_pair_nonneg (U : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (hleft : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t)) :
    ∀ t ∈ Icc 0 angle, 0 ≤ leftPairSurplus (normalizedProfile U h) h t := by
  intro t ht
  have hx := abscissae_unit_interval t ht
  unfold leftPairSurplus
  rw [normalizedProfile_eq U h _ hx.1, normalizedProfile_eq U h _ hx.2.1]
  have he : (U (leftAbscissa t) - 1) / h + (U (centerAbscissa t) - 1) / h +
      (2 - 2 * Real.cos t) / h =
      (U (leftAbscissa t) + U (centerAbscissa t) - 2 * Real.cos t) / h := by ring
  rw [he]
  exact div_nonneg (sub_nonneg.mpr (hleft t ht)) hh.le

theorem normalized_right_pair_nonneg (U : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (hright : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t)) :
    ∀ t ∈ Icc 0 angle, 0 ≤ leftPairSurplus (fun x => normalizedProfile U h (1 - x)) h t := by
  intro t ht
  have hx := abscissae_unit_interval t ht
  unfold leftPairSurplus
  dsimp only
  rw [normalizedProfile_eq U h _ hx.2.2.1, normalizedProfile_eq U h _ hx.2.2.2]
  have he : (U (1 - leftAbscissa t) - 1) / h + (U (1 - centerAbscissa t) - 1) / h +
      (2 - 2 * Real.cos t) / h =
      (U (1 - leftAbscissa t) + U (1 - centerAbscissa t) - 2 * Real.cos t) / h := by ring
  rw [he]
  exact div_nonneg (sub_nonneg.mpr (hright t ht)) hh.le

theorem normalized_retained_surplus (U : ℝ → ℝ) (hU : ContinuousOn U (Icc (0 : ℝ) 1))
    (h : ℝ) (hh : 0 < h)
    (hright : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t)) :
    h * ((∫ x in centralC..centralB, normalizedProfile U h x * centralDensity x) +
      leftAngularSurplus (normalizedProfile U h) h) ≤ (∫ x in (0 : ℝ)..1, U x) - targetArea := by
  have ht := retained_surplus_bound (normalizedProfile U h) (continuous_normalizedProfile U hU h) h hh
    (normalized_right_pair_nonneg U h hh hright)
  have he : (∫ x in (0 : ℝ)..1, 1 + h * normalizedProfile U h x) = ∫ x in (0 : ℝ)..1, U x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact normalizedProfile_reconstruct U h x hh.ne' hx
  simpa only [he] using ht

end

end TranslationCover.CentralAnalysis
