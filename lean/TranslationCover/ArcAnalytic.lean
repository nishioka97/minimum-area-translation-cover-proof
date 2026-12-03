import TranslationCover.Certificate

/-!
# The scalar and calculus part of the arc estimate

This file starts from the integrated arc bound produced by the aligned
placements in Section 6. The geometric construction of those placements and
that integrated bound are not asserted here. The circular correction and all
subsequent error estimates are proved using genuine interval integrals.
-/

namespace TranslationCover.ArcAnalytic

open Set MeasureTheory

noncomputable def psi (x : ℝ) : ℝ :=
  Real.sqrt (3 / 4 + x - x ^ 2) - Real.sqrt 3 / 2

noncomputable def circleCorrection (d : ℝ) : ℝ :=
  4 * ∫ x in (0 : ℝ)..(d / 2), psi x

theorem sqrtThree_inv : (Real.sqrt (3 : ℝ))⁻¹ = Real.sqrt 3 / 3 := by
  have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt (3 : ℝ) := by positivity
  have h : (1 : ℝ) / Real.sqrt 3 = Real.sqrt 3 / 3 :=
    (div_eq_iff (ne_of_gt hpos)).mpr (by nlinarith)
  simpa only [one_div] using h

/-- A square certificate for the circle correction. -/
theorem psi_square_certificate (x : ℝ) :
    (Real.sqrt 3 / 2 + (x - 4 * x ^ 2 / 3) / Real.sqrt 3) ^ 2 +
      (8 / 27 : ℝ) * x ^ 3 * (3 - 2 * x) = 3 / 4 + x - x ^ 2 := by
  have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [div_eq_mul_inv, sqrtThree_inv]
  calc
    _ = Real.sqrt 3 ^ 2 * (1 / 2 + x / 3 - 4 * x ^ 2 / 9) ^ 2 +
        (8 / 27 : ℝ) * x ^ 3 * (3 - 2 * x) := by ring
    _ = _ := by rw [hs]; ring

theorem psi_lower_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (x - 4 * x ^ 2 / 3) / Real.sqrt 3 ≤ psi x := by
  have hrem : 0 ≤ (8 / 27 : ℝ) * x ^ 3 * (3 - 2 * x) :=
    mul_nonneg (by positivity) (by linarith)
  have hsq : (Real.sqrt 3 / 2 + (x - 4 * x ^ 2 / 3) / Real.sqrt 3) ^ 2 ≤
      3 / 4 + x - x ^ 2 := by linarith [psi_square_certificate x]
  have h := Real.le_sqrt_of_sq_le hsq
  unfold psi
  linarith

noncomputable def correctionPrimitive (x : ℝ) : ℝ :=
  (x ^ 2 / 2 - 4 * x ^ 3 / 9) / Real.sqrt 3

theorem correctionPrimitive_hasDerivAt (x : ℝ) :
    HasDerivAt correctionPrimitive ((x - 4 * x ^ 2 / 3) / Real.sqrt 3) x := by
  unfold correctionPrimitive
  convert (((hasDerivAt_pow 2 x).div_const 2).sub
    (((hasDerivAt_pow 3 x).const_mul 4).div_const 9)).div_const (Real.sqrt 3) using 1 <;> ring

theorem integral_circle_minorant (d : ℝ) :
    4 * (∫ x in (0 : ℝ)..(d / 2), (x - 4 * x ^ 2 / 3) / Real.sqrt 3) =
      d ^ 2 / Real.sqrt 3 * (1 / 2 - 2 * d / 9) := by
  have hint : (∫ x in (0 : ℝ)..(d / 2), (x - 4 * x ^ 2 / 3) / Real.sqrt 3) =
      correctionPrimitive (d / 2) - correctionPrimitive 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      exact correctionPrimitive_hasDerivAt x
    · exact (by fun_prop : Continuous
        (fun x : ℝ => (x - 4 * x ^ 2 / 3) / Real.sqrt 3)).intervalIntegrable _ _
  rw [hint]
  unfold correctionPrimitive
  ring

theorem circleCorrection_lower_bound (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    d ^ 2 / Real.sqrt 3 * (1 / 2 - 2 * d / 9) ≤ circleCorrection d := by
  have hlow : IntervalIntegrable
      (fun x : ℝ => (x - 4 * x ^ 2 / 3) / Real.sqrt 3) volume 0 (d / 2) :=
    (by fun_prop : Continuous
      (fun x : ℝ => (x - 4 * x ^ 2 / 3) / Real.sqrt 3)).intervalIntegrable _ _
  have hpsi : IntervalIntegrable psi volume 0 (d / 2) :=
    (by unfold psi; fun_prop : Continuous psi).intervalIntegrable _ _
  have hint := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ d / 2) hlow hpsi
    (fun x hx => psi_lower_bound x hx.1 (by linarith [hx.2]))
  unfold circleCorrection
  rw [← integral_circle_minorant]
  linarith

theorem analytic_surplus_identity (d : ℝ) :
    d ^ 2 / Real.sqrt 3 * (1 / 2 - 2 * d / 9) -
      (Real.sqrt 3 * (1 + d) - 1 - d / 3) * d ^ 2 / 11 -
      (2 * d ^ 2 / 11) ^ 2 / Real.sqrt 3 =
      d ^ 2 * (1 / Real.sqrt 3 * Certificate.arcFactor d + 1 / 11 + d / 33) := by
  unfold Certificate.arcFactor
  simp only [div_eq_mul_inv, sqrtThree_inv]
  ring

/-- All effects of the rotation parameter are bounded explicitly. -/
theorem analytic_surplus_of_integrated_bound
    (d T eta I₂ : ℝ) (hd : 0 ≤ d) (hdmax : d ≤ 5 / 24)
    (hT : 1 + d / 3 ≤ T) (heta0 : 0 ≤ eta) (heta : eta ≤ 2 * d ^ 2 / 11)
    (hintegrated : 3 * d / 2 * (Real.sqrt 3 - T) + circleCorrection d -
      (Real.sqrt 3 * (1 + d) - T) * eta / 2 - eta ^ 2 / Real.sqrt 3 ≤ I₂) :
    3 * d / 2 * (Real.sqrt 3 - T) +
      d ^ 2 * (1 / Real.sqrt 3 * Certificate.arcFactor d + 1 / 11 + d / 33) ≤ I₂ := by
  have hspos : 0 < Real.sqrt (3 : ℝ) := by positivity
  have hs := Certificate.sqrt_three_bracket.1
  have hc0 : 0 ≤ Real.sqrt 3 * (1 + d) - 1 - d / 3 := by
    have hprod : 0 ≤ d * (Real.sqrt 3 - 1 / 3) := mul_nonneg hd (by linarith)
    linarith
  have herror₁ : (Real.sqrt 3 * (1 + d) - T) * eta / 2 ≤
      (Real.sqrt 3 * (1 + d) - 1 - d / 3) * d ^ 2 / 11 := by
    have hprod₁ := mul_nonneg heta0 (sub_nonneg.mpr hT)
    have hprod₂ := mul_le_mul_of_nonneg_left heta hc0
    nlinarith only [hprod₁, hprod₂]
  have hetaBound0 : 0 ≤ 2 * d ^ 2 / 11 := by positivity
  have hsq : eta ^ 2 ≤ (2 * d ^ 2 / 11) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr heta) (add_nonneg hetaBound0 heta0)
    nlinarith only [hprod]
  have herror₂ := div_le_div_of_nonneg_right hsq (le_of_lt hspos)
  have hcorrection := circleCorrection_lower_bound d hd (by linarith)
  have hid := analytic_surplus_identity d
  linarith only [hintegrated, herror₁, herror₂, hcorrection, hid]

theorem analytic_surplus_coefficient_ge_sixth
    (d : ℝ) (hd : 0 ≤ d) (hdmax : d ≤ 5 / 24) :
    1 / 6 ≤ 1 / Real.sqrt 3 * Certificate.arcFactor d + 1 / 11 + d / 33 := by
  have hspos : 0 < Real.sqrt (3 : ℝ) := by positivity
  have hsupper := Certificate.sqrt_three_bracket.2
  have hinv : (4 : ℝ) / 7 ≤ 1 / Real.sqrt 3 :=
    (le_div_iff₀ hspos).mpr (by linarith)
  have hfactor := Certificate.arcFactor_pos d hd hdmax
  have hproduct := mul_le_mul_of_nonneg_right hinv (le_of_lt hfactor)
  have hbound := Certificate.arcLower_gt_sixth d hd hdmax
  have hid := Certificate.arc_coefficient_identity d
  linarith

/-- The claimed arc estimate follows from the integrated geometric bound.
This theorem does not assume or prove the aligned-placement construction. -/
theorem arc_bound_of_integrated_bound
    (d T eta I₂ : ℝ) (hd : 0 ≤ d) (hdmax : d ≤ 5 / 24)
    (hT : 1 + d / 3 ≤ T) (heta0 : 0 ≤ eta) (heta : eta ≤ 2 * d ^ 2 / 11)
    (hintegrated : 3 * d / 2 * (Real.sqrt 3 - T) + circleCorrection d -
      (Real.sqrt 3 * (1 + d) - T) * eta / 2 - eta ^ 2 / Real.sqrt 3 ≤ I₂) :
    3 * d / 2 * (Real.sqrt 3 - T) + d ^ 2 / 6 ≤ I₂ := by
  have hsurplus := analytic_surplus_of_integrated_bound d T eta I₂ hd hdmax hT heta0 heta hintegrated
  have hcoeff := analytic_surplus_coefficient_ge_sixth d hd hdmax
  have hscaled := mul_le_mul_of_nonneg_left hcoeff (sq_nonneg d)
  linarith

theorem rational_arc_bound_of_integrated_bound
    (d T eta I₂ : ℝ) (hd : 0 ≤ d) (hdmax : d ≤ 5 / 24)
    (hT : 1 + d / 3 ≤ T) (heta0 : 0 ≤ eta) (heta : eta ≤ 2 * d ^ 2 / 11)
    (hintegrated : 3 * d / 2 * (Real.sqrt 3 - T) + circleCorrection d -
      (Real.sqrt 3 * (1 + d) - T) * eta / 2 - eta ^ 2 / Real.sqrt 3 ≤ I₂) :
    3 * d / 2 * (433 / 250 - T) + d ^ 2 / 6 ≤ I₂ := by
  have h := arc_bound_of_integrated_bound d T eta I₂ hd hdmax hT heta0 heta hintegrated
  have hs := Certificate.sqrt_three_bracket.1
  have hprod := mul_nonneg hd (sub_nonneg.mpr (le_of_lt hs))
  nlinarith only [h, hprod]

#print axioms circleCorrection_lower_bound
#print axioms rational_arc_bound_of_integrated_bound

end TranslationCover.ArcAnalytic
