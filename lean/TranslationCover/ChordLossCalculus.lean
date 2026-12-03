import TranslationCover.LossShape

/-! # A continuously extended density and calculus of the chord loss -/

namespace TranslationCover.LossShape

open TranslationCover.Certificate TranslationCover.Profile Set MeasureTheory

noncomputable section

def rhoExtended (x : ℝ) : ℝ := centralDensity (max centralC (min centralB x))

theorem rhoExtended_agrees (x : ℝ) (hx : x ∈ Icc centralC centralB) :
    rhoExtended x = centralDensity x := by
  simp only [rhoExtended, min_eq_right hx.2, max_eq_right hx.1]

@[fun_prop] theorem continuous_rhoExtended : Continuous rhoExtended := by
  exact centralDensity_continuousOn.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun x => ⟨le_max_left _ _, max_le
      (centralC_lt_half.le.trans half_lt_centralB.le) (min_le_left _ _)⟩)

def lossNormalized (v : ℝ) : ℝ :=
  (v - centralC) * ∫ t in (0 : ℝ)..1, (1 - t) * rhoExtended (centralC + (v - centralC) * t)

def lossSlope (v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * rhoExtended (centralC + (v - centralC) * t)

def densityPrimitive (v : ℝ) : ℝ := ∫ x in centralC..v, rhoExtended x
def momentPrimitive (v : ℝ) : ℝ := ∫ x in centralC..v, x * rhoExtended x

theorem continuous_lossNormalized : Continuous lossNormalized := by
  have hc : Continuous (fun v : ℝ =>
      ∫ t in Icc (0 : ℝ) 1, (1 - t) * rhoExtended (centralC + (v - centralC) * t)) :=
    continuous_parametric_integral_of_continuous
      (μ := volume) (s := Icc (0 : ℝ) 1)
      (by fun_prop) isCompact_Icc
  have heq : (fun v : ℝ => ∫ t in (0 : ℝ)..1,
      (1 - t) * rhoExtended (centralC + (v - centralC) * t)) =
      (fun v : ℝ => ∫ t in Icc (0 : ℝ) 1,
        (1 - t) * rhoExtended (centralC + (v - centralC) * t)) := by
    funext v
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
  unfold lossNormalized
  have hci : Continuous (fun v : ℝ => ∫ t in (0 : ℝ)..1,
      (1 - t) * rhoExtended (centralC + (v - centralC) * t)) := heq.symm ▸ hc
  exact (continuous_id.sub continuous_const).mul hci

theorem continuous_lossSlope : Continuous lossSlope := by
  have hc : Continuous (fun v : ℝ =>
      ∫ t in Icc (0 : ℝ) 1, t * rhoExtended (centralC + (v - centralC) * t)) :=
    continuous_parametric_integral_of_continuous
      (μ := volume) (s := Icc (0 : ℝ) 1)
      (by fun_prop) isCompact_Icc
  unfold lossSlope
  simpa only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    integral_Icc_eq_integral_Ioc] using hc

theorem lossNormalized_mul (v : ℝ) :
    (v - centralC) * lossNormalized v =
      ∫ x in centralC..v, (v - x) * rhoExtended x := by
  have h := intervalIntegral.smul_integral_comp_add_mul
    (a := (0 : ℝ)) (b := 1) (fun x : ℝ => (v - x) * rhoExtended x) (v - centralC) centralC
  simp only [smul_eq_mul, mul_zero, mul_one, add_zero, add_sub_cancel] at h
  have hi : (∫ t in (0 : ℝ)..1,
      (v - (centralC + (v - centralC) * t)) * rhoExtended (centralC + (v - centralC) * t)) =
      (v - centralC) * ∫ t in (0 : ℝ)..1,
        (1 - t) * rhoExtended (centralC + (v - centralC) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring
  rw [hi] at h
  exact h

theorem lossSlope_mul (v : ℝ) :
    (v - centralC) ^ 2 * lossSlope v =
      ∫ x in centralC..v, (x - centralC) * rhoExtended x := by
  have h := intervalIntegral.smul_integral_comp_add_mul
    (a := (0 : ℝ)) (b := 1) (fun x : ℝ => (x - centralC) * rhoExtended x) (v - centralC) centralC
  simp only [smul_eq_mul, mul_zero, mul_one, add_zero, add_sub_cancel] at h
  have hi : (∫ t in (0 : ℝ)..1,
      (centralC + (v - centralC) * t - centralC) * rhoExtended (centralC + (v - centralC) * t)) =
      (v - centralC) * ∫ t in (0 : ℝ)..1,
        t * rhoExtended (centralC + (v - centralC) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring
  rw [hi] at h
  unfold lossSlope
  nlinarith [h]

theorem weighted_integral_eq_primitives (v : ℝ) :
    (∫ x in centralC..v, (v - x) * rhoExtended x) =
      v * densityPrimitive v - momentPrimitive v := by
  simp_rw [sub_mul]
  have hq : Continuous (fun x : ℝ => x * rhoExtended x) := continuous_id.mul continuous_rhoExtended
  rw [intervalIntegral.integral_sub
    ((continuous_const.mul continuous_rhoExtended).intervalIntegrable _ _)
    (hq.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  rfl

theorem lossSlope_eq_primitives (v : ℝ) :
    (v - centralC) ^ 2 * lossSlope v = momentPrimitive v - centralC * densityPrimitive v := by
  rw [lossSlope_mul]
  simp_rw [sub_mul]
  have hq : Continuous (fun x : ℝ => x * rhoExtended x) := continuous_id.mul continuous_rhoExtended
  rw [intervalIntegral.integral_sub
    (hq.intervalIntegrable _ _)
    ((continuous_const.mul continuous_rhoExtended).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  rfl

theorem lossNormalized_eq_quotient (v : ℝ) (hv : v ≠ centralC) :
    lossNormalized v = (v * densityPrimitive v - momentPrimitive v) / (v - centralC) := by
  apply (eq_div_iff (sub_ne_zero.mpr hv)).mpr
  have h := lossNormalized_mul v
  rw [weighted_integral_eq_primitives] at h
  linarith

theorem lossNormalized_hasDerivAt (v : ℝ) (hv : v ≠ centralC) :
    HasDerivAt lossNormalized (lossSlope v) v := by
  have hP : HasDerivAt densityPrimitive (rhoExtended v) v :=
    (continuous_rhoExtended.integral_hasStrictDerivAt centralC v).hasDerivAt
  have hQ : HasDerivAt momentPrimitive (v * rhoExtended v) v :=
    ((continuous_id.mul continuous_rhoExtended).integral_hasStrictDerivAt centralC v).hasDerivAt
  have hnum : HasDerivAt (fun w : ℝ => w * densityPrimitive w - momentPrimitive w)
      (densityPrimitive v) v := by
    convert ((hasDerivAt_id v).mul hP).sub hQ using 1 <;> simp only [id_eq] <;> ring
  have hd := hnum.div ((hasDerivAt_id v).sub_const centralC) (sub_ne_zero.mpr hv)
  have heq : lossNormalized =ᶠ[nhds v]
      (fun w : ℝ => (w * densityPrimitive w - momentPrimitive w) / (w - centralC)) := by
    filter_upwards [eventually_ne_nhds hv] with w hw
    exact lossNormalized_eq_quotient w hw
  convert hd.congr_of_eventuallyEq heq using 1
  have hs := lossSlope_eq_primitives v
  field_simp [sub_ne_zero.mpr hv]
  nlinarith [hs]

theorem lossNormalized_eq_chordLoss (v : ℝ) (hvc : centralC ≤ v) (hvb : v ≤ centralB) :
    lossNormalized v = chordLoss v := by
  rcases hvc.eq_or_lt with heq | hlt
  · subst v
    simp [lossNormalized, chordLoss]
  have hi : (∫ x in centralC..v, (v - x) * rhoExtended x) =
      ∫ x in centralC..v, (v - x) * centralDensity x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hlt.le] at hx
    dsimp only
    rw [rhoExtended_agrees x ⟨hx.1, hx.2.trans hvb⟩]
  have he := lossNormalized_mul v
  rw [hi] at he
  unfold chordLoss
  apply (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mpr
  linarith

end

end TranslationCover.LossShape
