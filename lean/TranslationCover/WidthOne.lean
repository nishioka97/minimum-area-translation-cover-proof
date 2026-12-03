import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-!
# The analytic width-one inequality

This file formalizes the one-dimensional integral identity and inequality in
Section 3 of `translation_cover_revised.tex`.  The hypotheses are the explicit
paired-section inequalities; no geometric theorem is assumed in this module.
-/

open Set MeasureTheory Real

noncomputable section

namespace TranslationCover.WidthOne

def angle : ℝ := Real.pi / 6
def leftAbscissa (t : ℝ) : ℝ := 1 - Real.cos (angle - t)
def centerAbscissa (t : ℝ) : ℝ := 1 - Real.cos (angle + t)
def corner : ℝ := 1 - Real.sqrt 3 / 2
def targetArea : ℝ := Real.pi / 6 + 2 * Real.sqrt 3 - 3

def sectionIntegrand (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sin (angle - t) *
    (U (leftAbscissa t) + U (centerAbscissa t) +
      U (1 - leftAbscissa t) + U (1 - centerAbscissa t)) +
    Real.sqrt 3 * Real.sin t *
      (U (centerAbscissa t) + U (1 - centerAbscissa t))

def baselineIntegrand (t : ℝ) : ℝ :=
  4 * Real.sin (angle - t) * Real.cos t + 2 * Real.sqrt 3 * Real.sin t

lemma angle_pos : 0 < angle := by unfold angle; positivity
lemma angle_nonneg : 0 ≤ angle := angle_pos.le

@[simp] lemma sin_angle : Real.sin angle = 1 / 2 := Real.sin_pi_div_six
@[simp] lemma cos_angle : Real.cos angle = Real.sqrt 3 / 2 := Real.cos_pi_div_six

@[simp] lemma cos_two_angle : Real.cos (angle + angle) = 1 / 2 := by
  have h : angle + angle = Real.pi / 3 := by unfold angle; ring
  rw [h, Real.cos_pi_div_three]

@[simp] lemma leftAbscissa_zero : leftAbscissa 0 = corner := by
  simp [leftAbscissa, corner]

@[simp] lemma leftAbscissa_angle : leftAbscissa angle = 0 := by
  simp [leftAbscissa]

@[simp] lemma centerAbscissa_zero : centerAbscissa 0 = corner := by
  simp [centerAbscissa, corner]

@[simp] lemma centerAbscissa_angle : centerAbscissa angle = 1 / 2 := by
  norm_num [centerAbscissa]

lemma continuous_leftAbscissa : Continuous leftAbscissa := by
  unfold leftAbscissa
  fun_prop

lemma continuous_centerAbscissa : Continuous centerAbscissa := by
  unfold centerAbscissa
  fun_prop

lemma hasDerivAt_leftAbscissa (t : ℝ) :
    HasDerivAt leftAbscissa (-Real.sin (angle - t)) t := by
  simpa [leftAbscissa] using
    (((hasDerivAt_id t).const_sub angle).cos.const_sub 1)

lemma hasDerivAt_centerAbscissa (t : ℝ) :
    HasDerivAt centerAbscissa (Real.sin (angle + t)) t := by
  simpa [centerAbscissa] using
    (((hasDerivAt_id t).const_add angle).cos.const_sub 1)

lemma sin_weight_identity (t : ℝ) :
    Real.sin (angle + t) =
      Real.sin (angle - t) + Real.sqrt 3 * Real.sin t := by
  rw [Real.sin_add, Real.sin_sub, cos_angle]
  ring

lemma reflect_integral (U : ℝ → ℝ) (hU : Continuous U) :
    (∫ x in (0 : ℝ)..(1 / 2 : ℝ), (U x + U (1 - x))) =
      ∫ x in (0 : ℝ)..1, U x := by
  have hUr : Continuous (fun x : ℝ => U (1 - x)) := by fun_prop
  rw [intervalIntegral.integral_add (hU.intervalIntegrable _ _)
    (hUr.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_sub_left]
  norm_num
  exact intervalIntegral.integral_add_adjacent_intervals
    (hU.intervalIntegrable _ _) (hU.intervalIntegrable _ _)

/-- The exact pairing identity, with the two weights in a single integral. -/
theorem section_integral_identity (U : ℝ → ℝ) (hU : Continuous U) :
    (∫ x in (0 : ℝ)..1, U x) =
      ∫ t in (0 : ℝ)..angle,
        Real.sin (angle - t) *
          (U (leftAbscissa t) + U (centerAbscissa t) +
            U (1 - leftAbscissa t) + U (1 - centerAbscissa t)) +
          Real.sqrt 3 * Real.sin t *
            (U (centerAbscissa t) + U (1 - centerAbscissa t)) := by
  let G : ℝ → ℝ := fun x => U x + U (1 - x)
  have hG : Continuous G := hU.add (hU.comp (continuous_const.sub continuous_id))
  have hz0 := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := angle) (f := leftAbscissa)
    (f' := fun t => -Real.sin (angle - t)) (g := G)
    (fun t _ => hasDerivAt_leftAbscissa t)
    (by fun_prop) hG
  have hs0 := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := angle) (f := centerAbscissa)
    (f' := fun t => Real.sin (angle + t)) (g := G)
    (fun t _ => hasDerivAt_centerAbscissa t)
    (by fun_prop) hG
  have hz : (∫ t in (0 : ℝ)..angle, Real.sin (angle - t) * G (leftAbscissa t)) =
      ∫ x in (0 : ℝ)..corner, G x := by
    calc
      _ = -(∫ t in (0 : ℝ)..angle, (G ∘ leftAbscissa) t *
          (-Real.sin (angle - t))) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro t _
        simp only [Function.comp_apply]
        ring
      _ = -(∫ x in corner..(0 : ℝ), G x) := by simpa using congrArg Neg.neg hz0
      _ = _ := by rw [intervalIntegral.integral_symm, neg_neg]
  have hs : (∫ t in (0 : ℝ)..angle, Real.sin (angle + t) * G (centerAbscissa t)) =
      ∫ x in corner..(1 / 2 : ℝ), G x := by
    simpa [Function.comp_apply, mul_comm] using hs0
  have hlc : Continuous (fun t => Real.sin (angle - t) * G (leftAbscissa t)) :=
    (Real.continuous_sin.comp (continuous_const.sub continuous_id)).mul
      (hG.comp continuous_leftAbscissa)
  have hrc : Continuous (fun t => Real.sin (angle + t) * G (centerAbscissa t)) :=
    (Real.continuous_sin.comp (continuous_const.add continuous_id)).mul
      (hG.comp continuous_centerAbscissa)
  calc
    _ = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), G x := (reflect_integral U hU).symm
    _ = (∫ x in (0 : ℝ)..corner, G x) +
        ∫ x in corner..(1 / 2 : ℝ), G x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hG.intervalIntegrable _ _) (hG.intervalIntegrable _ _)).symm
    _ = (∫ t in (0 : ℝ)..angle, Real.sin (angle - t) * G (leftAbscissa t)) +
        ∫ t in (0 : ℝ)..angle, Real.sin (angle + t) * G (centerAbscissa t) := by
      rw [hz, hs]
    _ = ∫ t in (0 : ℝ)..angle,
        (Real.sin (angle - t) * G (leftAbscissa t) +
          Real.sin (angle + t) * G (centerAbscissa t)) :=
      (intervalIntegral.integral_add (hlc.intervalIntegrable _ _) (hrc.intervalIntegrable _ _)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [sin_weight_identity]
      dsimp [G]
      ring

lemma centerAbscissa_mem (t : ℝ) (ht : t ∈ Icc 0 angle) :
    centerAbscissa t ∈ Icc corner (1 / 2 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi
    (x := angle) (y := angle + t) angle_nonneg
    (by unfold angle at *; linarith [ht.1, ht.2]) (by linarith [ht.1])
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi
    (x := angle + t) (y := angle + angle) (by linarith [ht.1, angle_nonneg])
    (by unfold angle; linarith) (by linarith [ht.2])
  rw [cos_angle] at h1
  rw [cos_two_angle] at h2
  constructor <;> dsimp [centerAbscissa, corner] <;> linarith

lemma corner_le_half : corner ≤ (1 / 2 : ℝ) := by
  have h := centerAbscissa_mem 0 ⟨le_rfl, angle_nonneg⟩
  simpa using h.2

lemma corner_nonneg : 0 ≤ corner := by
  have h := Real.cos_le_one angle
  rw [cos_angle] at h
  dsimp [corner]
  linarith

lemma sqrt_three_half_le_one : Real.sqrt 3 / 2 ≤ (1 : ℝ) := by
  simpa using Real.cos_le_one angle

lemma leftAbscissa_mem (t : ℝ) (ht : t ∈ Icc 0 angle) :
    leftAbscissa t ∈ Icc 0 corner := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi
    (x := angle - t) (y := angle) (by linarith [ht.2])
    (by unfold angle; linarith [Real.pi_pos]) (by linarith [ht.1])
  rw [cos_angle] at h
  have hc := Real.cos_le_one (angle - t)
  constructor <;> dsimp [leftAbscissa, corner] <;> linarith

lemma abscissae_unit_interval (t : ℝ) (ht : t ∈ Icc 0 angle) :
    leftAbscissa t ∈ Icc (0 : ℝ) 1 ∧ centerAbscissa t ∈ Icc (0 : ℝ) 1 ∧
      1 - leftAbscissa t ∈ Icc (0 : ℝ) 1 ∧
      1 - centerAbscissa t ∈ Icc (0 : ℝ) 1 := by
  have hz := leftAbscissa_mem t ht
  have hs := centerAbscissa_mem t ht
  have hc := corner_nonneg
  have hc' := corner_le_half
  constructor
  · exact ⟨hz.1, by linarith [hz.2]⟩
  constructor
  · exact ⟨hc.trans hs.1, by linarith [hs.2]⟩
  constructor
  · constructor <;> linarith [hz.1, hz.2]
  · constructor <;> linarith [hs.1, hs.2]

lemma central_values {U : ℝ → ℝ}
    (hc : ∀ x ∈ Icc corner (Real.sqrt 3 / 2), 1 ≤ U x)
    (t : ℝ) (ht : t ∈ Icc 0 angle) :
    2 ≤ U (centerAbscissa t) + U (1 - centerAbscissa t) := by
  have hs := centerAbscissa_mem t ht
  have hb : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have := corner_le_half
    dsimp [corner] at this
    linarith
  have h1 := hc (centerAbscissa t) ⟨hs.1, hs.2.trans hb⟩
  have h2 := hc (1 - centerAbscissa t) (by
    constructor
    · linarith [corner_le_half, hs.2]
    · dsimp [corner] at hs
      linarith [hs.1])
  linarith

lemma baseline_integral :
    (∫ t in (0 : ℝ)..angle,
      (4 * Real.sin (angle - t) * Real.cos t +
        2 * Real.sqrt 3 * Real.sin t)) = targetArea := by
  have heq : (fun t : ℝ => 4 * Real.sin (angle - t) * Real.cos t +
      2 * Real.sqrt 3 * Real.sin t) =
      (fun t : ℝ => (2 * (Real.cos t)^2 -
        (2 * Real.sqrt 3) * (Real.sin t * Real.cos t)) +
        (2 * Real.sqrt 3) * Real.sin t) := by
    funext t
    rw [Real.sin_sub, sin_angle, cos_angle]
    ring
  rw [heq]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t : ℝ => 2 * (Real.cos t)^2 -
      (2 * Real.sqrt 3) * (Real.sin t * Real.cos t))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => (2 * Real.sqrt 3) * Real.sin t)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun t : ℝ => 2 * (Real.cos t)^2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ =>
      (2 * Real.sqrt 3) * (Real.sin t * Real.cos t))).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_cos_sq,
    integral_sin_mul_cos₁, integral_sin,
    Real.cos_zero, Real.sin_zero, cos_angle, sin_angle]
  have hsqrt : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  dsimp [targetArea, angle]
  nlinarith

/-- The sharp width-one bound in its one-dimensional analytic form. -/
theorem paired_section_lower_bound (U : ℝ → ℝ) (hU : Continuous U)
    (hleft : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t))
    (hcentral : ∀ x ∈ Icc corner (Real.sqrt 3 / 2), 1 ≤ U x) :
    targetArea ≤ ∫ x in (0 : ℝ)..1, U x := by
  rw [section_integral_identity U hU, ← baseline_integral]
  apply intervalIntegral.integral_mono_on angle_nonneg
    ((by fun_prop : Continuous (fun t : ℝ =>
      4 * Real.sin (angle - t) * Real.cos t +
        2 * Real.sqrt 3 * Real.sin t)).intervalIntegrable _ _)
    ((by
      unfold leftAbscissa centerAbscissa
      fun_prop : Continuous (fun t : ℝ =>
        Real.sin (angle - t) *
          (U (leftAbscissa t) + U (centerAbscissa t) +
            U (1 - leftAbscissa t) + U (1 - centerAbscissa t)) +
          Real.sqrt 3 * Real.sin t *
            (U (centerAbscissa t) + U (1 - centerAbscissa t)))).intervalIntegrable _ _)
  intro t ht
  have hl := hleft t ht
  have hr := hright t ht
  have hc := central_values hcentral t ht
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1
    (by unfold angle at ht; linarith [ht.2, Real.pi_pos])
  have has : 0 ≤ Real.sin (angle - t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
      (by unfold angle; linarith [ht.1, Real.pi_pos])
  have hp := mul_le_mul_of_nonneg_left (add_le_add hl hr) has
  have hc' := mul_le_mul_of_nonneg_left hc (mul_nonneg (Real.sqrt_nonneg 3) hs)
  nlinarith

lemma paired_section_pointwise {U : ℝ → ℝ}
    (hleft : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t))
    (hcentral : ∀ x ∈ Icc corner (Real.sqrt 3 / 2), 1 ≤ U x)
    (t : ℝ) (ht : t ∈ Icc 0 angle) :
    baselineIntegrand t ≤ sectionIntegrand U t := by
  have hl := hleft t ht
  have hr := hright t ht
  have hc := central_values hcentral t ht
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1
    (by unfold angle at ht; linarith [ht.2, Real.pi_pos])
  have has : 0 ≤ Real.sin (angle - t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
      (by unfold angle; linarith [ht.1, Real.pi_pos])
  have hp := mul_le_mul_of_nonneg_left (add_le_add hl hr) has
  have hc' := mul_le_mul_of_nonneg_left hc (mul_nonneg (Real.sqrt_nonneg 3) hs)
  dsimp [baselineIntegrand, sectionIntegrand]
  nlinarith

/-- Equality forces the middle section to have length one. -/
theorem middle_eq_one_of_integral_eq (U : ℝ → ℝ) (hU : Continuous U)
    (hleft : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t))
    (hcentral : ∀ x ∈ Icc corner (Real.sqrt 3 / 2), 1 ≤ U x)
    (heq : (∫ x in (0 : ℝ)..1, U x) = targetArea) : U (1 / 2) = 1 := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc corner (Real.sqrt 3 / 2) := by
    constructor
    · exact corner_le_half
    · have := corner_le_half
      dsimp [corner] at this
      linarith
  have hmid := hcentral (1 / 2) hhalf
  by_contra hne
  have hgt : 1 < U (1 / 2) := lt_of_le_of_ne hmid (Ne.symm hne)
  have hbc : Continuous baselineIntegrand := by
    unfold baselineIntegrand
    fun_prop
  have hsc : Continuous (sectionIntegrand U) := by
    unfold sectionIntegrand leftAbscissa centerAbscissa
    fun_prop
  have hstrict : (∫ t in (0 : ℝ)..angle, baselineIntegrand t) <
      ∫ t in (0 : ℝ)..angle, sectionIntegrand U t := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      angle_pos hbc.continuousOn hsc.continuousOn
    · intro t ht
      exact paired_section_pointwise hleft hright hcentral t (Ioc_subset_Icc_self ht)
    · refine ⟨angle, ⟨angle_nonneg, le_rfl⟩, ?_⟩
      have hsqrt : 0 < Real.sqrt (3 : ℝ) := by positivity
      dsimp [baselineIntegrand, sectionIntegrand]
      simp only [sub_self, Real.sin_zero, zero_mul, zero_add,
        centerAbscissa_angle, sin_angle]
      norm_num
      nlinarith
  have hbase : (∫ t in (0 : ℝ)..angle, baselineIntegrand t) = targetArea :=
    baseline_integral
  have hsect : (∫ t in (0 : ℝ)..angle, sectionIntegrand U t) = targetArea := by
    unfold sectionIntegrand
    rw [← section_integral_identity U hU, heq]
  linarith

private def unitExtension (U : ℝ → ℝ) (x : ℝ) : ℝ := U (max 0 (min 1 x))

private lemma unitExtension_agrees (U : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unitExtension U x = U x := by
  simp only [unitExtension, min_eq_right hx.2, max_eq_right hx.1]

private lemma continuous_unitExtension (U : ℝ → ℝ)
    (hU : ContinuousOn U (Icc (0 : ℝ) 1)) : Continuous (unitExtension U) := by
  exact hU.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)

/-- Only continuity on the actual interval is needed. -/
theorem paired_section_lower_bound_on (U : ℝ → ℝ)
    (hU : ContinuousOn U (Icc (0 : ℝ) 1))
    (hleft : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t))
    (hcentral : ∀ x ∈ Icc corner (Real.sqrt 3 / 2), 1 ≤ U x) :
    targetArea ≤ ∫ x in (0 : ℝ)..1, U x := by
  have hl : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤
      unitExtension U (leftAbscissa t) + unitExtension U (centerAbscissa t) := by
    intro t ht
    have hm := abscissae_unit_interval t ht
    rw [unitExtension_agrees U hm.1, unitExtension_agrees U hm.2.1]
    exact hleft t ht
  have hr : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤
      unitExtension U (1 - leftAbscissa t) + unitExtension U (1 - centerAbscissa t) := by
    intro t ht
    have hm := abscissae_unit_interval t ht
    rw [unitExtension_agrees U hm.2.2.1, unitExtension_agrees U hm.2.2.2]
    exact hright t ht
  have hc : ∀ x ∈ Icc corner (Real.sqrt 3 / 2), 1 ≤ unitExtension U x := by
    intro x hx
    rw [unitExtension_agrees U ⟨corner_nonneg.trans hx.1,
      hx.2.trans sqrt_three_half_le_one⟩]
    exact hcentral x hx
  have h := paired_section_lower_bound (unitExtension U) (continuous_unitExtension U hU)
    hl hr hc
  convert h using 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  exact (unitExtension_agrees U hx).symm

theorem middle_eq_one_of_integral_eq_on (U : ℝ → ℝ)
    (hU : ContinuousOn U (Icc (0 : ℝ) 1))
    (hleft : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t))
    (hcentral : ∀ x ∈ Icc corner (Real.sqrt 3 / 2), 1 ≤ U x)
    (heq : (∫ x in (0 : ℝ)..1, U x) = targetArea) : U (1 / 2) = 1 := by
  have hl : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤
      unitExtension U (leftAbscissa t) + unitExtension U (centerAbscissa t) := by
    intro t ht
    have hm := abscissae_unit_interval t ht
    rw [unitExtension_agrees U hm.1, unitExtension_agrees U hm.2.1]
    exact hleft t ht
  have hr : ∀ t ∈ Icc 0 angle, 2 * Real.cos t ≤
      unitExtension U (1 - leftAbscissa t) + unitExtension U (1 - centerAbscissa t) := by
    intro t ht
    have hm := abscissae_unit_interval t ht
    rw [unitExtension_agrees U hm.2.2.1, unitExtension_agrees U hm.2.2.2]
    exact hright t ht
  have hc : ∀ x ∈ Icc corner (Real.sqrt 3 / 2), 1 ≤ unitExtension U x := by
    intro x hx
    rw [unitExtension_agrees U ⟨corner_nonneg.trans hx.1,
      hx.2.trans sqrt_three_half_le_one⟩]
    exact hcentral x hx
  have he : (∫ x in (0 : ℝ)..1, unitExtension U x) = targetArea := by
    rw [← heq]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact unitExtension_agrees U hx
  have h := middle_eq_one_of_integral_eq (unitExtension U) (continuous_unitExtension U hU)
    hl hr hc he
  rwa [unitExtension_agrees U (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)] at h

/-- Concavity recovers the central constraint from the paired endpoint constraints. -/
lemma central_bound_of_concave {U : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) U)
    (hleft : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t)) :
    ∀ x ∈ Icc corner (Real.sqrt 3 / 2), 1 ≤ U x := by
  have h0 : (0 : ℝ) ∈ Icc 0 angle := ⟨le_rfl, angle_nonneg⟩
  have hl := hleft 0 h0
  have hr := hright 0 h0
  simp only [Real.cos_zero, mul_one, leftAbscissa_zero, centerAbscissa_zero] at hl hr
  have he : 1 - corner = Real.sqrt 3 / 2 := by dsimp [corner]; ring
  rw [he] at hr
  have hcl : 1 ≤ U corner := by linarith
  have hcr : 1 ≤ U (Real.sqrt 3 / 2) := by linarith
  have hb : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have := corner_le_half
    dsimp [corner] at this
    linarith
  have hcm : corner ∈ Icc (0 : ℝ) 1 := ⟨corner_nonneg, by linarith [corner_le_half]⟩
  have hbm : Real.sqrt 3 / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith, sqrt_three_half_le_one⟩
  intro x hx
  have hm : x ∈ segment ℝ corner (Real.sqrt 3 / 2) := by
    rw [segment_eq_Icc (by linarith [corner_le_half] : corner ≤ Real.sqrt 3 / 2)]
    exact hx
  exact (le_min hcl hcr).trans (hconc.ge_on_segment hcm hbm hm)

theorem concave_paired_section_lower_bound (U : ℝ → ℝ)
    (hU : ContinuousOn U (Icc (0 : ℝ) 1))
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) U)
    (hleft : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t)) :
    targetArea ≤ ∫ x in (0 : ℝ)..1, U x :=
  paired_section_lower_bound_on U hU hleft hright (central_bound_of_concave hconc hleft hright)

theorem concave_middle_eq_one_of_integral_eq (U : ℝ → ℝ)
    (hU : ContinuousOn U (Icc (0 : ℝ) 1))
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) U)
    (hleft : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t))
    (heq : (∫ x in (0 : ℝ)..1, U x) = targetArea) : U (1 / 2) = 1 :=
  middle_eq_one_of_integral_eq_on U hU hleft hright
    (central_bound_of_concave hconc hleft hright) heq

end TranslationCover.WidthOne
