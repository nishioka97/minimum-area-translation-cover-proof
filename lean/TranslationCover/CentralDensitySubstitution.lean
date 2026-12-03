import TranslationCover.LossComparisons
import TranslationCover.WidthOne

/-! # The angular origin of the central density and the retained surplus -/

namespace TranslationCover.CentralAnalysis

open TranslationCover.Certificate TranslationCover.Profile TranslationCover.LossShape
  TranslationCover.WidthOne Set MeasureTheory

noncomputable section

@[simp] theorem corner_eq_c : corner = centralC := rfl

theorem density_at_centerAbscissa (t : ℝ) (ht : t ∈ Icc 0 angle) :
    Real.sin (angle + t) * centralDensity (centerAbscissa t) = Real.sqrt 3 * Real.sin t := by
  have hs := centerAbscissa_mem t ht
  rw [corner_eq_c] at hs
  have hsin : 0 < Real.sin (angle + t) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [ht.1, angle_pos]) (by unfold angle at *; linarith [ht.2, Real.pi_pos])
  have hrad : centerAbscissa t * (2 - centerAbscissa t) = Real.sin (angle + t) ^ 2 := by
    unfold centerAbscissa
    nlinarith [Real.sin_sq_add_cos_sq (angle + t)]
  have hone : 1 - centerAbscissa t = Real.cos (angle + t) := by unfold centerAbscissa; ring
  have htrig : Real.sin t = centralB * Real.sin (angle + t) -
      (1 / 2 : ℝ) * Real.cos (angle + t) := by
    calc
      Real.sin t = Real.sin ((angle + t) - angle) := by congr 1; ring
      _ = _ := by rw [Real.sin_sub, sin_angle, cos_angle]; unfold centralB; ring
  rw [centralDensity_left _ hs.2]
  unfold rhoLeft
  rw [hrad, Real.sqrt_sq hsin.le, hone, htrig]
  unfold centralB
  field_simp only [hsin.ne']
  nlinarith [congrArg (fun q : ℝ => Real.sin (angle + t) * q)
    (Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num))]

theorem density_angular_integral (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ t in (0 : ℝ)..angle,
      Real.sqrt 3 * Real.sin t * (F (centerAbscissa t) + F (1 - centerAbscissa t))) =
      ∫ x in centralC..centralB, F x * centralDensity x := by
  let G : ℝ → ℝ := fun x => (F x + F (1 - x)) * rhoExtended x
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hs0 := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := angle) (f := centerAbscissa)
    (f' := fun t => Real.sin (angle + t)) (g := G)
    (fun t _ => hasDerivAt_centerAbscissa t) (by fun_prop) hG
  have hs : (∫ t in (0 : ℝ)..angle,
      Real.sqrt 3 * Real.sin t * (F (centerAbscissa t) + F (1 - centerAbscissa t))) =
      ∫ x in centralC..((1 : ℝ) / 2), (F x + F (1 - x)) * centralDensity x := by
    calc
      _ = ∫ t in (0 : ℝ)..angle, (G ∘ centerAbscissa) t * Real.sin (angle + t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le angle_nonneg] at ht
        have hm := centerAbscissa_mem t ht
        rw [corner_eq_c] at hm
        dsimp [G]
        rw [rhoExtended_agrees _ ⟨hm.1, hm.2.trans half_lt_centralB.le⟩]
        have hh := density_at_centerAbscissa t ht
        nlinarith [congrArg (fun q : ℝ => q * (F (centerAbscissa t) + F (1 - centerAbscissa t))) hh]
      _ = ∫ x in centralC..((1 : ℝ) / 2), G x := by simpa only [centerAbscissa_zero, centerAbscissa_angle, corner_eq_c] using hs0
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le centralC_lt_half.le] at hx
        dsimp [G]
        rw [rhoExtended_agrees x ⟨hx.1, hx.2.trans half_lt_centralB.le⟩]
  rw [hs]
  have hsym := integral_symmetrize_half (fun x => F x * centralDensity x)
    (hF.continuousOn.mul centralDensity_continuousOn)
  rw [← hsym]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [centralDensity_reflection]
  ring

def leftPairSurplus (F : ℝ → ℝ) (h t : ℝ) : ℝ :=
  F (leftAbscissa t) + F (centerAbscissa t) + (2 - 2 * Real.cos t) / h

def leftAngularSurplus (F : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..angle, Real.sin (angle - t) * leftPairSurplus F h t

@[fun_prop] theorem continuous_leftPairSurplus (F : ℝ → ℝ) (hF : Continuous F) (h : ℝ) :
    Continuous (leftPairSurplus F h) := by
  unfold leftPairSurplus
  exact ((hF.comp continuous_leftAbscissa).add (hF.comp continuous_centerAbscissa)).add
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).div_const h)

theorem leftAngularSurplus_nonneg (F : ℝ → ℝ) (h : ℝ)
    (hpair : ∀ t ∈ Icc 0 angle, 0 ≤ leftPairSurplus F h t) :
    0 ≤ leftAngularSurplus F h := by
  apply intervalIntegral.integral_nonneg angle_nonneg
  intro t ht
  apply mul_nonneg _ (hpair t ht)
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
    (by unfold angle at *; linarith [ht.1, Real.pi_pos])

theorem excess_surplus_identity (F : ℝ → ℝ) (hF : Continuous F) (h : ℝ) (hh : h ≠ 0) :
    (∫ x in (0 : ℝ)..1, 1 + h * F x) - targetArea =
      h * ((∫ x in centralC..centralB, F x * centralDensity x) +
        leftAngularSurplus F h + leftAngularSurplus (fun x => F (1 - x)) h) := by
  have hU : Continuous (fun x => 1 + h * F x) := continuous_const.add (continuous_const.mul hF)
  rw [section_integral_identity _ hU, ← baseline_integral]
  rw [← density_angular_integral F hF]
  have hc (G : ℝ → ℝ) (hG : Continuous G) :
      Continuous (fun t => Real.sin (angle - t) * leftPairSurplus G h t) :=
    (Real.continuous_sin.comp (continuous_const.sub continuous_id)).mul (continuous_leftPairSurplus G hG h)
  have hρ : Continuous (fun t => Real.sqrt 3 * Real.sin t *
      (F (centerAbscissa t) + F (1 - centerAbscissa t))) := by
    exact (continuous_const.mul Real.continuous_sin).mul
      ((hF.comp continuous_centerAbscissa).add
        (hF.comp (continuous_const.sub continuous_centerAbscissa)))
  unfold leftAngularSurplus
  rw [← intervalIntegral.integral_add (hρ.intervalIntegrable _ _) ((hc F hF).intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((hρ.add (hc F hF)).intervalIntegrable _ _)
      ((hc (fun x => F (1 - x)) (hF.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  have hsection : Continuous (fun t =>
      Real.sin (angle - t) * ((1 + h * F (leftAbscissa t)) + (1 + h * F (centerAbscissa t)) +
        (1 + h * F (1 - leftAbscissa t)) + (1 + h * F (1 - centerAbscissa t))) +
      Real.sqrt 3 * Real.sin t * ((1 + h * F (centerAbscissa t)) + (1 + h * F (1 - centerAbscissa t)))) := by
    unfold leftAbscissa centerAbscissa
    fun_prop
  rw [← intervalIntegral.integral_sub (hsection.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t => 4 * Real.sin (angle - t) * Real.cos t + 2 * Real.sqrt 3 * Real.sin t)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [leftPairSurplus]
  field_simp only [hh]
  ring

theorem retained_surplus_bound (F : ℝ → ℝ) (hF : Continuous F) (h : ℝ) (hh : 0 < h)
    (hright : ∀ t ∈ Icc 0 angle, 0 ≤ leftPairSurplus (fun x => F (1 - x)) h t) :
    h * ((∫ x in centralC..centralB, F x * centralDensity x) + leftAngularSurplus F h) ≤
      (∫ x in (0 : ℝ)..1, 1 + h * F x) - targetArea := by
  rw [excess_surplus_identity F hF h hh.ne']
  have hr := leftAngularSurplus_nonneg (fun x => F (1 - x)) h hright
  nlinarith

end

end TranslationCover.CentralAnalysis
