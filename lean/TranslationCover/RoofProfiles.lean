import TranslationCover.MixedComparisons

/-! # Piecewise chord profiles integrated against the central density -/

namespace TranslationCover.LossShape

open TranslationCover.Certificate TranslationCover.Profile Set MeasureTheory

noncomputable section

def lossRamp (v x : ℝ) : ℝ := max 0 (v - x) / (v - centralC)

def centralRoof (l r x : ℝ) : ℝ := 1 - lossRamp l x - lossRamp (1 - r) (1 - x)

@[fun_prop] theorem continuous_lossRamp (v : ℝ) : Continuous (lossRamp v) := by
  unfold lossRamp
  fun_prop

@[fun_prop] theorem continuous_centralRoof (l r : ℝ) : Continuous (centralRoof l r) := by
  unfold centralRoof
  exact (continuous_const.sub (continuous_lossRamp l)).sub
    ((continuous_lossRamp (1 - r)).comp (continuous_const.sub continuous_id))

theorem lossRamp_zero (v x : ℝ) (hvx : v ≤ x) : lossRamp v x = 0 := by
  simp [lossRamp, max_eq_left (sub_nonpos.mpr hvx)]

theorem lossRamp_formula (v x : ℝ) (hxv : x ≤ v) : lossRamp v x = (v - x) / (v - centralC) := by
  simp [lossRamp, max_eq_right (sub_nonneg.mpr hxv)]

theorem centralRoof_left (l r x : ℝ) (hcl : centralC < l) (hlr : l ≤ r) (hxl : x ≤ l) :
    centralRoof l r x = (x - centralC) / (l - centralC) := by
  rw [centralRoof, lossRamp_formula l x hxl, lossRamp_zero (1 - r) (1 - x) (by linarith)]
  field_simp [sub_ne_zero.mpr hcl.ne']
  <;> ring

theorem centralRoof_middle (l r x : ℝ) (hlx : l ≤ x) (hxr : x ≤ r) : centralRoof l r x = 1 := by
  rw [centralRoof, lossRamp_zero l x hlx, lossRamp_zero (1 - r) (1 - x) (by linarith)]
  ring

theorem centralRoof_right (l r x : ℝ) (hlr : l ≤ r) (hrb : r < centralB) (hrx : r ≤ x) :
    centralRoof l r x = (centralB - x) / (centralB - r) := by
  rw [centralRoof, lossRamp_zero l x (hlr.trans hrx),
    lossRamp_formula (1 - r) (1 - x) (by linarith)]
  unfold centralC
  have hb : centralB - r ≠ 0 := by linarith
  have he : 1 - r - (1 - centralB) = centralB - r := by ring
  rw [he]
  field_simp
  <;> ring

theorem central_weighted_integrable (f : ℝ → ℝ) (hf : Continuous f)
    (a b : ℝ) (ha : centralC ≤ a) (hb : b ≤ centralB) (hab : a ≤ b) :
    IntervalIntegrable (fun x => f x * centralDensity x) volume a b := by
  exact (hf.continuousOn.mul
    (centralDensity_continuousOn.mono (Icc_subset_Icc ha hb))).intervalIntegrable_of_Icc hab

theorem lossRamp_integral (v : ℝ) (hvc : centralC ≤ v) (hvb : v ≤ centralB) :
    (∫ x in centralC..centralB, lossRamp v x * centralDensity x) = lossNormalized v := by
  have hleft : (∫ x in centralC..v, lossRamp v x * centralDensity x) = chordLoss v := by
    unfold chordLoss
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hvc] at hx
    dsimp only
    rw [lossRamp_formula v x hx.2]
    ring
  have hright : (∫ x in v..centralB, lossRamp v x * centralDensity x) = 0 := by
    calc
      _ = ∫ _ in v..centralB, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hvb] at hx
        simp only [lossRamp_zero v x hx.1, zero_mul]
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (central_weighted_integrable (lossRamp v) (continuous_lossRamp v) centralC v le_rfl hvb hvc)
    (central_weighted_integrable (lossRamp v) (continuous_lossRamp v) v centralB hvc le_rfl hvb)
  rw [hleft, hright, add_zero] at hsplit
  rw [← hsplit, ← lossNormalized_eq_chordLoss v hvc hvb]

theorem centralRoof_integral (l r : ℝ) (hlc : centralC ≤ l) (hlb : l ≤ centralB)
    (hrc : centralC ≤ r) (hrb : r ≤ centralB) :
    (∫ x in centralC..centralB, centralRoof l r x * centralDensity x) =
      centralMass - lossNormalized l - lossNormalized (1 - r) := by
  have hcb := centralC_lt_half.le.trans half_lt_centralB.le
  have hri : 1 - r ∈ Icc centralC centralB :=
    ⟨by unfold centralC; linarith, by unfold centralC at hrc; linarith⟩
  have hreflect := intervalIntegral.integral_comp_sub_left
    (a := centralC) (b := centralB) (fun x => lossRamp (1 - r) x * centralDensity x) 1
  simp only [centralDensity_reflection, one_sub_centralB, one_sub_centralC] at hreflect
  simp_rw [centralRoof, sub_mul, one_mul]
  rw [intervalIntegral.integral_sub
    ((centralDensity_intervalIntegrable centralC centralB le_rfl le_rfl hcb).sub
      (central_weighted_integrable (lossRamp l) (continuous_lossRamp l) centralC centralB le_rfl le_rfl hcb))
    (central_weighted_integrable (fun x => lossRamp (1 - r) (1 - x))
      ((continuous_lossRamp (1 - r)).comp (continuous_const.sub continuous_id)) centralC centralB le_rfl le_rfl hcb),
    intervalIntegral.integral_sub
      (centralDensity_intervalIntegrable centralC centralB le_rfl le_rfl hcb)
      (central_weighted_integrable (lossRamp l) (continuous_lossRamp l) centralC centralB le_rfl le_rfl hcb),
    centralDensity_mass, lossRamp_integral l hlc hlb, hreflect,
    lossRamp_integral (1 - r) hri.1 hri.2]

theorem concave_rising_chord (F : ℝ → ℝ) (a b x : ℝ)
    (hF : ConcaveOn ℝ (Icc a b) F) (hab : a < b) (hx : x ∈ Icc a b)
    (hFa : 0 ≤ F a) (hFb : F b = 1) : (x - a) / (b - a) ≤ F x := by
  have hh := concave_secant_lower F a b x hF hab hx
  rw [hFb, mul_one] at hh
  have hn := mul_nonneg (sub_nonneg.mpr hx.2) hFa
  have hq := div_nonneg hn (sub_nonneg.mpr hab.le)
  rw [add_div] at hh
  linarith

theorem concave_falling_chord (F : ℝ → ℝ) (a b x : ℝ)
    (hF : ConcaveOn ℝ (Icc a b) F) (hab : a < b) (hx : x ∈ Icc a b)
    (hFa : F a = 1) (hFb : 0 ≤ F b) : (b - x) / (b - a) ≤ F x := by
  have hh := concave_secant_lower F a b x hF hab hx
  rw [hFa, mul_one] at hh
  have hn := mul_nonneg (sub_nonneg.mpr hx.1) hFb
  have hq := div_nonneg hn (sub_nonneg.mpr hab.le)
  rw [add_div] at hh
  linarith

theorem centralRoof_le_profile (F : ℝ → ℝ) (l r : ℝ)
    (hF : ConcaveOn ℝ (Icc centralC centralB) F)
    (hlc : centralC ≤ l) (hlr : l ≤ r) (hrb : r < centralB)
    (hFc : 0 ≤ F centralC) (hFb : 0 ≤ F centralB)
    (hP : ∀ x ∈ Icc l r, F x = 1) :
    ∀ x ∈ Icc centralC centralB, centralRoof l r x ≤ F x := by
  intro x hx
  by_cases hxl : x < l
  · rw [centralRoof_left l r x (hx.1.trans_lt hxl) hlr hxl.le]
    exact concave_rising_chord F centralC l x
      (hF.subset (Icc_subset_Icc le_rfl (hlr.trans hrb.le)) (convex_Icc _ _))
      (hx.1.trans_lt hxl) ⟨hx.1, hxl.le⟩ hFc (hP l ⟨le_rfl, hlr⟩)
  · by_cases hxr : x ≤ r
    · rw [centralRoof_middle l r x (le_of_not_gt hxl) hxr, hP x ⟨le_of_not_gt hxl, hxr⟩]
    · rw [centralRoof_right l r x hlr hrb (le_of_not_ge hxr)]
      exact concave_falling_chord F r centralB x
        (hF.subset (Icc_subset_Icc (hlc.trans hlr) le_rfl) (convex_Icc _ _))
        hrb ⟨(lt_of_not_ge hxr).le, hx.2⟩ (hP r ⟨hlr, le_rfl⟩) hFb

theorem weighted_centralRoof_lower (F : ℝ → ℝ) (l r : ℝ)
    (hFc : ContinuousOn F (Icc centralC centralB))
    (hF : ConcaveOn ℝ (Icc centralC centralB) F)
    (hlc : centralC ≤ l) (hlr : l ≤ r) (hrb : r < centralB)
    (hFc0 : 0 ≤ F centralC) (hFb0 : 0 ≤ F centralB)
    (hP : ∀ x ∈ Icc l r, F x = 1) :
    centralMass - lossNormalized l - lossNormalized (1 - r) ≤
      ∫ x in centralC..centralB, F x * centralDensity x := by
  rw [← centralRoof_integral l r hlc (hlr.trans hrb.le) (hlc.trans hlr) hrb.le]
  apply intervalIntegral.integral_mono_on (μ := volume)
    (centralC_lt_half.le.trans half_lt_centralB.le)
    (central_weighted_integrable _ (continuous_centralRoof l r) centralC centralB le_rfl le_rfl
      (centralC_lt_half.le.trans half_lt_centralB.le))
    ((hFc.mul centralDensity_continuousOn).intervalIntegrable_of_Icc (centralC_lt_half.le.trans half_lt_centralB.le))
  intro x hx
  exact mul_le_mul_of_nonneg_right
    (centralRoof_le_profile F l r hF hlc hlr hrb hFc0 hFb0 hP x hx) (density_nonneg x hx)

end

end TranslationCover.LossShape
