import TranslationCover.AlignedParameters

/-! # Actual integrals of the circular rises -/

noncomputable section
open Set MeasureTheory

namespace TranslationCover.Alignment

def circleHeight (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)
def arcRise (q x : ℝ) : ℝ := circleHeight (q - x) - circleHeight q
def arcIntegral (q l : ℝ) : ℝ := ∫ x in (0 : ℝ)..l, arcRise q x
def circlePrimitive (x : ℝ) : ℝ := (x * circleHeight x + Real.arcsin x) / 2

theorem circleHeight_continuous : Continuous circleHeight := by
  unfold circleHeight
  fun_prop

theorem arcRise_continuous (q : ℝ) : Continuous (arcRise q) := by
  unfold arcRise
  exact (circleHeight_continuous.comp (continuous_const.sub continuous_id)).sub continuous_const

theorem circleHeight_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt circleHeight (-x / circleHeight x) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hd := ((hasDerivAt_pow 2 x).const_sub 1).sqrt (ne_of_gt hpos)
  convert hd using 1 <;> simp only [circleHeight] <;> ring

theorem circlePrimitive_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt circlePrimitive (circleHeight x) x := by
  have hh := circleHeight_hasDerivAt hx
  have ha := Real.hasDerivAt_arcsin (ne_of_gt hx.1) (ne_of_lt hx.2)
  have hpos : 0 < circleHeight x := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  have hsq : circleHeight x ^ 2 = 1 - x ^ 2 :=
    Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  convert (((hasDerivAt_id x).mul hh).add ha).div_const 2 using 1
  dsimp only
  change circleHeight x = (1 * circleHeight x + x * (-x / circleHeight x) +
    1 / circleHeight x) / 2
  field_simp
  nlinarith only [hsq]

theorem integral_circleHeight {u v : ℝ}
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hv : v ∈ Ioo (-1 : ℝ) 1) :
    (∫ x in u..v, circleHeight x) = circlePrimitive v - circlePrimitive u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    apply circlePrimitive_hasDerivAt
    exact ⟨(lt_min hu.1 hv.1).trans_le hx.1, hx.2.trans_lt (max_lt hu.2 hv.2)⟩
  · exact circleHeight_continuous.intervalIntegrable _ _

theorem arcIntegral_evaluation {q l : ℝ}
    (hq : q ∈ Ioo (-1 : ℝ) 1) (hql : q - l ∈ Ioo (-1 : ℝ) 1) :
    arcIntegral q l = circlePrimitive q - circlePrimitive (q - l) - l * circleHeight q := by
  unfold arcIntegral arcRise
  have hi : IntervalIntegrable (fun x : ℝ => circleHeight (q - x)) volume 0 l :=
    (circleHeight_continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun _ : ℝ => circleHeight q) volume 0 l :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi hj]
  rw [intervalIntegral.integral_comp_sub_left]
  simp only [sub_zero, intervalIntegral.integral_const, smul_eq_mul]
  rw [integral_circleHeight hql hq]

theorem arcIntegral_hasDerivAt (q l : ℝ) :
    HasDerivAt (arcIntegral q) (arcRise q l) l := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((arcRise_continuous q).intervalIntegrable _ _)
    (arcRise_continuous q).aestronglyMeasurable.stronglyMeasurableAtFilter
    (arcRise_continuous q).continuousAt

theorem arcIntegral_continuous (q : ℝ) : Continuous (arcIntegral q) :=
  continuous_iff_continuousAt.mpr fun x => (arcIntegral_hasDerivAt q x).continuousAt

theorem arcRise_nonneg {q x : ℝ} (hx : 0 ≤ x) (hxq : x ≤ q) (hq : q ≤ 1) :
    0 ≤ arcRise q x := by
  have hsq : (q - x) ^ 2 ≤ q ^ 2 := by nlinarith
  unfold arcRise circleHeight
  exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))

theorem arcRise_monotone {q d : ℝ} (hdq : d ≤ q) :
    MonotoneOn (arcRise q) (Icc (0 : ℝ) d) := by
  intro x hx y hy hxy
  unfold arcRise circleHeight
  apply sub_le_sub_right
  apply Real.sqrt_le_sqrt
  nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem arcIntegral_convex {q d : ℝ} (hdq : d ≤ q) :
    ConvexOn ℝ (Icc (0 : ℝ) d) (arcIntegral q) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (arcIntegral_continuous q).continuousOn
  · intro x _
    exact (arcIntegral_hasDerivAt q x).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(arcIntegral_hasDerivAt q x).deriv, (arcIntegral_hasDerivAt q y).deriv]
    exact arcRise_monotone hdq (interior_subset hx) (interior_subset hy) hxy

theorem arcIntegral_monotone {q d : ℝ} (hdq : d ≤ q) (hq : q ≤ 1) :
    MonotoneOn (arcIntegral q) (Icc (0 : ℝ) d) := by
  intro x hx y hy hxy
  apply intervalIntegral.integral_mono_interval le_rfl hx.1 hxy
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact arcRise_nonneg hz.1.le (hz.2.trans (hy.2.trans hdq)) hq
  · exact (arcRise_continuous q).intervalIntegrable _ _

theorem arcIntegral_midpoint {q d l₁ l₂ : ℝ} (hdq : d ≤ q)
    (h₁ : l₁ ∈ Icc (0 : ℝ) d) (h₂ : l₂ ∈ Icc (0 : ℝ) d) :
    2 * arcIntegral q ((l₁ + l₂) / 2) ≤ arcIntegral q l₁ + arcIntegral q l₂ := by
  have h := (arcIntegral_convex hdq).2 h₁ h₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at h
  have he : (1 / 2 : ℝ) * l₁ + (1 / 2 : ℝ) * l₂ = (l₁ + l₂) / 2 := by ring
  rw [he] at h
  linarith

theorem circleHeight_sin {x : ℝ} (hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    circleHeight (Real.sin x) = Real.cos x := by
  have hc := Real.cos_nonneg_of_mem_Icc hx
  unfold circleHeight
  rw [show 1 - Real.sin x ^ 2 = Real.cos x ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq x], Real.sqrt_sq hc]

theorem half_circleHeight : circleHeight (1 / 2) = Real.sqrt 3 / 2 := by
  have hh := circleHeight_sin (x := WidthOne.angle)
    ⟨by unfold WidthOne.angle; linarith [Real.pi_pos],
      by unfold WidthOne.angle; linarith [Real.pi_pos]⟩
  simpa using hh

theorem circleCorrection_eq_arcIntegral (d : ℝ) :
    ArcAnalytic.circleCorrection d = 4 * arcIntegral (1 / 2) (d / 2) := by
  unfold ArcAnalytic.circleCorrection arcIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  unfold ArcAnalytic.psi arcRise
  rw [half_circleHeight]
  unfold circleHeight
  rw [show 1 - ((1 : ℝ) / 2 - x) ^ 2 = 3 / 4 + x - x ^ 2 by ring]

theorem qPlus_qMinus_range {φ : ℝ} (hφ : φ ∈ Icc 0 WidthOne.angle) :
    qPlus φ ∈ Ioo (-1 : ℝ) 1 ∧ qMinus φ ∈ Ioo (-1 : ℝ) 1 := by
  have hθp : WidthOne.angle + φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp [WidthOne.angle] at *
    constructor <;> linarith [hφ.1, hφ.2, Real.pi_pos]
  have hθm : WidthOne.angle - φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp [WidthOne.angle] at *
    constructor <;> linarith [hφ.1, hφ.2, Real.pi_pos]
  have hsin {x : ℝ} (hx : x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
      Real.sin x ∈ Ioo (-1 : ℝ) 1 := by
    have hc := Real.cos_pos_of_mem_Ioo hx
    have ht := Real.sin_sq_add_cos_sq x
    constructor <;> nlinarith [sq_pos_of_pos hc, Real.neg_one_le_sin x, Real.sin_le_one x]
  exact ⟨hsin hθp, hsin hθm⟩

/-- Exact cancellation of the common lower limit and of the inverse sines. -/
theorem paired_arc_cancellation {φ d : ℝ} (hφ : φ ∈ Icc 0 WidthOne.angle)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    2 * arcIntegral (qPlus φ) ((d + shiftGap φ) / 2) +
      2 * arcIntegral (qMinus φ) ((d - shiftGap φ) / 2 - rotationError φ) =
    ArcAnalytic.circleCorrection d + Real.sqrt 3 * (1 + d) * rotationError φ -
      Real.sqrt 3 * rotationError φ ^ 2 := by
  have hrange := qPlus_qMinus_range hφ
  have hcommon : qPlus φ - (d + shiftGap φ) / 2 = (1 - d) / 2 := by
    unfold shiftGap
    ring
  have hcommon' : qMinus φ - ((d - shiftGap φ) / 2 - rotationError φ) =
      (1 - d) / 2 := by
    have := qPlus_qMinus φ
    unfold shiftGap rotationError
    linarith
  have hc : (1 - d) / 2 ∈ Ioo (-1 : ℝ) 1 := by constructor <;> linarith
  rw [arcIntegral_evaluation hrange.1 (hcommon.symm ▸ hc),
    arcIntegral_evaluation hrange.2 (hcommon'.symm ▸ hc), hcommon, hcommon',
    circleCorrection_eq_arcIntegral,
    arcIntegral_evaluation (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1)
      (by constructor <;> linarith : (1 / 2 : ℝ) - d / 2 ∈ Ioo (-1 : ℝ) 1)]
  have hθp : WidthOne.angle + φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp [WidthOne.angle] at *
    constructor <;> linarith [hφ.1, hφ.2, Real.pi_pos]
  have hθm : WidthOne.angle - φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp [WidthOne.angle] at *
    constructor <;> linarith [hφ.1, hφ.2, Real.pi_pos]
  have hhp : circleHeight (qPlus φ) = Real.cos (WidthOne.angle + φ) :=
    circleHeight_sin hθp
  have hhm : circleHeight (qMinus φ) = Real.cos (WidthOne.angle - φ) :=
    circleHeight_sin hθm
  have hap : Real.arcsin (qPlus φ) = WidthOne.angle + φ :=
    Real.arcsin_sin hθp.1 hθp.2
  have ham : Real.arcsin (qMinus φ) = WidthOne.angle - φ :=
    Real.arcsin_sin hθm.1 hθm.2
  have ha0 : Real.arcsin (1 / 2 : ℝ) = WidthOne.angle := by
    rw [← WidthOne.sin_angle]
    exact Real.arcsin_sin (by unfold WidthOne.angle; linarith [Real.pi_pos])
      (by unfold WidthOne.angle; linarith [Real.pi_pos])
  unfold circlePrimitive
  rw [hhp, hhm, half_circleHeight, hap, ham, ha0,
    show (1 / 2 : ℝ) - d / 2 = (1 - d) / 2 by ring]
  simp only [Real.cos_add, Real.cos_sub, WidthOne.cos_angle, WidthOne.sin_angle]
  rw [qPlus_formula, qMinus_formula]
  unfold shiftGap rotationError
  rw [qPlus_formula]
  have ht := Real.sin_sq_add_cos_sq φ
  nlinarith [congrArg (fun x : ℝ => Real.sqrt 3 * x) ht]

theorem circleHeight_lower_half {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    Real.sqrt 3 / 2 ≤ circleHeight x := by
  rw [← half_circleHeight]
  unfold circleHeight
  apply Real.sqrt_le_sqrt
  nlinarith [hx.1, hx.2]

theorem circleHeight_diff_le {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    circleHeight x - circleHeight y ≤ (y - x) / Real.sqrt 3 := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have hx1 : x ≤ 1 / 2 := hxy.trans hy
  have hxH := circleHeight_lower_half ⟨hx, hx1⟩
  have hyH := circleHeight_lower_half ⟨hy0, hy⟩
  have hdiff : 0 ≤ circleHeight x - circleHeight y := by
    apply sub_nonneg.mpr
    unfold circleHeight
    apply Real.sqrt_le_sqrt
    nlinarith
  have hxSq : circleHeight x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hySq : circleHeight y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
  have h1 := mul_nonneg hdiff
    (show 0 ≤ circleHeight x + circleHeight y - Real.sqrt 3 by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1 - x - y by linarith)
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt (3 : ℝ))).mpr
  nlinarith only [h1, h2, hxSq, hySq]

theorem negative_arcIntegral_upper {q l : ℝ}
    (hq : 0 ≤ q) (hl : l ≤ 0) (hql : q - l ≤ 1 / 2) :
    2 * arcIntegral q l ≤ l ^ 2 / Real.sqrt 3 := by
  have hidentity : arcIntegral q l = ∫ x in l..0, -arcRise q x := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm]
    simp [arcIntegral]
  have hle : ∀ x ∈ Icc l (0 : ℝ), -arcRise q x ≤ -x / Real.sqrt 3 := by
    intro x hx
    have h := circleHeight_diff_le hq (by linarith [hx.2] : q ≤ q - x)
      (by linarith [hx.1] : q - x ≤ 1 / 2)
    unfold arcRise
    convert h using 1 <;> ring
  have hi := intervalIntegral.integral_mono_on (μ := volume) hl
    ((arcRise_continuous q).neg.intervalIntegrable l 0)
    ((by fun_prop : Continuous (fun x : ℝ => -x / Real.sqrt 3)).intervalIntegrable l 0) hle
  have he : (∫ x in l..0, -x / Real.sqrt 3) = l ^ 2 / (2 * Real.sqrt 3) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, integral_id]
    ring
  rw [← hidentity, he] at hi
  convert mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring

theorem arcIntegral_truncate_lower {q l η : ℝ}
    (hη : 0 ≤ η) (hq : 0 ≤ q) (hl : -η ≤ l)
    (hql : q - min l 0 ≤ 1 / 2) :
    2 * arcIntegral q l - η ^ 2 / Real.sqrt 3 ≤
      2 * arcIntegral q (max 0 l) := by
  by_cases hl0 : 0 ≤ l
  · rw [max_eq_right hl0]
    have hnonneg : 0 ≤ η ^ 2 / Real.sqrt 3 := by positivity
    linarith
  · have hln : l ≤ 0 := le_of_not_ge hl0
    rw [min_eq_left hln] at hql
    rw [max_eq_left hln]
    have hu := negative_arcIntegral_upper hq hln hql
    have hsq : l ^ 2 ≤ η ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hsq (Real.sqrt_nonneg 3)
    have hzero : arcIntegral q 0 = 0 := by simp [arcIntegral]
    rw [hzero, mul_zero]
    linarith

end TranslationCover.Alignment
