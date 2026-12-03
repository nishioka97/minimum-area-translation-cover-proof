import TranslationCover.CentralDensitySubstitution
import TranslationCover.Profile

/-!
# Lower bounds for the actual retained angular surplus

The decreasing abscissa substitution turns the angular integral into an
ordinary integral on the left corner interval. The plateau and the adjacent
chord then give the two surplus bounds required by the profile estimates.
-/

noncomputable section

namespace TranslationCover.CentralAnalysis

open Set MeasureTheory TranslationCover.WidthOne TranslationCover.Certificate

def inverseLeftAngle (z : ℝ) : ℝ := angle - Real.arccos (1 - z)

theorem inverseLeftAngle_continuous : Continuous inverseLeftAngle := by
  unfold inverseLeftAngle
  fun_prop

theorem inverseLeftAngle_leftAbscissa (t : ℝ) (ht : t ∈ Icc 0 angle) :
    inverseLeftAngle (leftAbscissa t) = t := by
  unfold inverseLeftAngle leftAbscissa
  rw [show 1 - (1 - Real.cos (angle - t)) = Real.cos (angle - t) by ring]
  rw [Real.arccos_cos (by linarith [ht.2] : 0 ≤ angle - t)
    (by unfold angle at *; linarith [ht.1, Real.pi_pos] : angle - t ≤ Real.pi)]
  ring

theorem exists_leftAbscissa (z : ℝ) (hz : z ∈ Icc 0 centralC) :
    ∃ t ∈ Icc 0 angle, leftAbscissa t = z := by
  have h := intermediate_value_Icc' angle_nonneg continuous_leftAbscissa.continuousOn
  apply h
  simpa only [leftAbscissa_angle, leftAbscissa_zero, corner_eq_c] using hz

theorem inverseLeftAngle_mem (z : ℝ) (hz : z ∈ Icc 0 centralC) :
    inverseLeftAngle z ∈ Icc 0 angle := by
  obtain ⟨t, ht, rfl⟩ := exists_leftAbscissa z hz
  rwa [inverseLeftAngle_leftAbscissa t ht]

theorem leftAbscissa_inverseLeftAngle (z : ℝ) (hz : z ∈ Icc 0 centralC) :
    leftAbscissa (inverseLeftAngle z) = z := by
  obtain ⟨t, ht, rfl⟩ := exists_leftAbscissa z hz
  rw [inverseLeftAngle_leftAbscissa t ht]

theorem leftAngularSurplus_horizontal (F : ℝ → ℝ) (hF : Continuous F) (h : ℝ) :
    leftAngularSurplus F h =
      ∫ z in (0 : ℝ)..centralC, leftPairSurplus F h (inverseLeftAngle z) := by
  let G : ℝ → ℝ := fun z => leftPairSurplus F h (inverseLeftAngle z)
  have hG : Continuous G := (continuous_leftPairSurplus F hF h).comp inverseLeftAngle_continuous
  have hs := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := angle) (f := leftAbscissa)
    (f' := fun t => -Real.sin (angle - t)) (g := G)
    (fun t _ => hasDerivAt_leftAbscissa t) (by fun_prop) hG
  have heq : (∫ t in (0 : ℝ)..angle, (G ∘ leftAbscissa) t * (-Real.sin (angle - t))) =
      -leftAngularSurplus F h := by
    rw [leftAngularSurplus, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le angle_nonneg] at ht
    simp only [Function.comp_apply, G, inverseLeftAngle_leftAbscissa t ht]
    ring
  rw [heq, leftAbscissa_zero, leftAbscissa_angle, corner_eq_c] at hs
  have hflip : (∫ z in centralC..(0 : ℝ), G z) = -(∫ z in (0 : ℝ)..centralC, G z) :=
    intervalIntegral.integral_symm _ _
  change leftAngularSurplus F h = ∫ z in (0 : ℝ)..centralC, G z
  linarith

theorem leftPairSurplus_inverse_ge (F : ℝ → ℝ) {h z : ℝ} (hh : 0 < h)
    (hFn : ∀ x ∈ Icc centralC centralB, 0 ≤ F x) (hz : z ∈ Icc 0 centralC) :
    F z ≤ leftPairSurplus F h (inverseLeftAngle z) := by
  have ht := inverseLeftAngle_mem z hz
  have hs := centerAbscissa_mem (inverseLeftAngle z) ht
  rw [corner_eq_c] at hs
  have hFs := hFn _ ⟨hs.1, hs.2.trans half_lt_centralB.le⟩
  have hcos := Real.cos_le_one (inverseLeftAngle z)
  have hcorr : 0 ≤ (2 - 2 * Real.cos (inverseLeftAngle z)) / h :=
    div_nonneg (by linarith) hh.le
  unfold leftPairSurplus
  rw [leftAbscissa_inverseLeftAngle z hz]
  linarith

theorem leftAngularSurplus_inside_lower (F : ℝ → ℝ) (hF : Continuous F)
    (m δ h : ℝ) (hh : 0 < h) (hm : centralC ≤ m)
    (hFn : ∀ x ∈ Icc centralC centralB, 0 ≤ F x)
    (hP : ∀ x ∈ Icc (max 0 (m - δ)) m, F x = 1)
    (hpair : ∀ t ∈ Icc 0 angle, 0 ≤ leftPairSurplus F h t) :
    max 0 (centralC - max 0 (m - δ)) ≤ leftAngularSurplus F h := by
  let a := max 0 (m - δ)
  have ha0 : 0 ≤ a := le_max_left _ _
  by_cases hac : centralC ≤ a
  · rw [max_eq_left (sub_nonpos.mpr hac)]
    exact leftAngularSurplus_nonneg F h hpair
  have hac : a ≤ centralC := (lt_of_not_ge hac).le
  rw [max_eq_right (sub_nonneg.mpr hac), leftAngularSurplus_horizontal F hF]
  let G : ℝ → ℝ := fun z => leftPairSurplus F h (inverseLeftAngle z)
  have hG : Continuous G := (continuous_leftPairSurplus F hF h).comp inverseLeftAngle_continuous
  have hbase : 0 ≤ ∫ z in (0 : ℝ)..a, G z := by
    apply intervalIntegral.integral_nonneg ha0
    intro z hz
    exact hpair _ (inverseLeftAngle_mem z ⟨hz.1, hz.2.trans hac⟩)
  have hupper := intervalIntegral.integral_mono_on (μ := volume) hac
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a centralC)
    (hG.intervalIntegrable a centralC) (fun z hz => by
      have h := leftPairSurplus_inverse_ge F hh hFn ⟨ha0.trans hz.1, hz.2⟩
      rw [hP z ⟨hz.1, hz.2.trans hm⟩] at h
      exact h)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hupper
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG.intervalIntegrable 0 a) (hG.intervalIntegrable a centralC)
  change centralC - a ≤ ∫ z in (0 : ℝ)..centralC, G z
  linarith

theorem concave_chord_from_peak_interval (F : ℝ → ℝ) {m x : ℝ}
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) centralB) F)
    (hm0 : 0 ≤ m) (hmb : m < centralB) (hx : x ∈ Icc m centralB)
    (hFm : F m = 1) (hFb : 0 ≤ F centralB) :
    (centralB - x) / (centralB - m) ≤ F x := by
  have hs := Profile.concave_secant_lower F m centralB x
    (hconc.subset (Icc_subset_Icc hm0 le_rfl) (convex_Icc _ _)) hmb hx
  rw [hFm, mul_one] at hs
  have hn := mul_nonneg (sub_nonneg.mpr hx.1) hFb
  exact (div_le_div_of_nonneg_right (by linarith)
    (sub_nonneg.mpr hmb.le)).trans hs

theorem paired_abscissae_sum_le_half (t : ℝ) (ht : t ∈ Icc 0 angle) :
    leftAbscissa t + centerAbscissa t ≤ 1 / 2 := by
  have hcos : centralB ≤ Real.cos t := by
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi ht.1
      (by unfold angle; linarith [Real.pi_pos] : angle ≤ Real.pi) ht.2
    simpa only [cos_angle, centralB] using hc
  have hb0 : 0 ≤ centralB := half_lt_centralB.le.trans' (by norm_num)
  have hp := mul_nonneg hb0 (sub_nonneg.mpr hcos)
  have he : leftAbscissa t + centerAbscissa t = 2 - 2 * centralB * Real.cos t := by
    unfold leftAbscissa centerAbscissa centralB
    rw [Real.cos_sub, Real.cos_add, cos_angle]
    ring
  rw [he]
  nlinarith [centralB_sq]

theorem leftPairSurplus_left_chord (F : ℝ → ℝ) {h m z : ℝ}
    (hh : 0 < h) (hm0 : 0 ≤ m) (hmc : m < centralC)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) centralB) F)
    (hFm : F m = 1) (hFb : 0 ≤ F centralB) (hz : z ∈ Icc m centralC) :
    (2 * centralB - 1 / 2) / (centralB - m) ≤
      leftPairSurplus F h (inverseLeftAngle z) := by
  have hmb : m < centralB := hmc.trans (centralC_lt_half.trans half_lt_centralB)
  have hz0c : z ∈ Icc (0 : ℝ) centralC := ⟨hm0.trans hz.1, hz.2⟩
  have ht := inverseLeftAngle_mem z hz0c
  have hs := centerAbscissa_mem (inverseLeftAngle z) ht
  rw [corner_eq_c] at hs
  have hzbound := concave_chord_from_peak_interval F hconc hm0 hmb
    ⟨hz.1, hz.2.trans (centralC_lt_half.le.trans half_lt_centralB.le)⟩ hFm hFb
  have hsbound := concave_chord_from_peak_interval F hconc hm0 hmb
    ⟨hmc.le.trans hs.1, hs.2.trans half_lt_centralB.le⟩ hFm hFb
  have hsum := paired_abscissae_sum_le_half (inverseLeftAngle z) ht
  rw [leftAbscissa_inverseLeftAngle z hz0c] at hsum
  have hcorr : 0 ≤ (2 - 2 * Real.cos (inverseLeftAngle z)) / h :=
    div_nonneg (by linarith [Real.cos_le_one (inverseLeftAngle z)]) hh.le
  have hrat : (2 * centralB - 1 / 2) / (centralB - m) ≤
      (centralB - z) / (centralB - m) +
        (centralB - centerAbscissa (inverseLeftAngle z)) / (centralB - m) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hmb.le)
    linarith
  unfold leftPairSurplus
  rw [leftAbscissa_inverseLeftAngle z hz0c]
  linarith

theorem leftAngularSurplus_left_lower (F : ℝ → ℝ) (hF : Continuous F)
    (m δ h : ℝ) (hh : 0 < h) (hm0 : 0 ≤ m) (hmc : m < centralC) (hδ : 0 ≤ δ)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) centralB) F)
    (hFn : ∀ x ∈ Icc centralC centralB, 0 ≤ F x)
    (hP : ∀ x ∈ Icc (max 0 (m - δ)) m, F x = 1)
    (hpair : ∀ t ∈ Icc 0 angle, 0 ≤ leftPairSurplus F h t) :
    min m δ + (2 * centralB - 1 / 2) * (centralC - m) / (centralB - m) ≤
      leftAngularSurplus F h := by
  let a := max 0 (m - δ)
  let G : ℝ → ℝ := fun z => leftPairSurplus F h (inverseLeftAngle z)
  have ha0 : 0 ≤ a := le_max_left _ _
  have ham : a ≤ m := max_le hm0 (by linarith)
  have hG : Continuous G := (continuous_leftPairSurplus F hF h).comp inverseLeftAngle_continuous
  have hbase : 0 ≤ ∫ z in (0 : ℝ)..a, G z := by
    apply intervalIntegral.integral_nonneg ha0
    intro z hz
    exact hpair _ (inverseLeftAngle_mem z ⟨hz.1, hz.2.trans (ham.trans hmc.le)⟩)
  have hplateau := intervalIntegral.integral_mono_on (μ := volume) ham
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a m)
    (hG.intervalIntegrable a m) (fun z hz => by
      have h := leftPairSurplus_inverse_ge F hh hFn ⟨ha0.trans hz.1, hz.2.trans hmc.le⟩
      rw [hP z hz] at h
      exact h)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hplateau
  have hFm : F m = 1 := hP m ⟨ham, le_rfl⟩
  have hFb : 0 ≤ F centralB :=
    hFn centralB ⟨centralC_lt_half.le.trans half_lt_centralB.le, le_rfl⟩
  have hchord := intervalIntegral.integral_mono_on (μ := volume) hmc.le
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => (2 * centralB - 1 / 2) / (centralB - m)) volume m centralC)
    (hG.intervalIntegrable m centralC)
    (fun z hz => leftPairSurplus_left_chord F hh hm0 hmc hconc hFm hFb hz)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hchord
  have hsum1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG.intervalIntegrable 0 a) (hG.intervalIntegrable a m)
  have hsum2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG.intervalIntegrable 0 m) (hG.intervalIntegrable m centralC)
  have hlength : m - a = min m δ := by
    dsimp [a]
    by_cases hmδ : m ≤ δ
    · rw [max_eq_left (by linarith), min_eq_left hmδ]
      ring
    · rw [max_eq_right (by linarith), min_eq_right (le_of_not_ge hmδ)]
      ring
  have heq : (centralC - m) * ((2 * centralB - 1 / 2) / (centralB - m)) =
      (2 * centralB - 1 / 2) * (centralC - m) / (centralB - m) := by ring
  rw [heq] at hchord
  rw [← hlength, leftAngularSurplus_horizontal F hF]
  change m - a + (2 * centralB - 1 / 2) * (centralC - m) / (centralB - m) ≤
    ∫ z in (0 : ℝ)..centralC, G z
  linarith

end TranslationCover.CentralAnalysis
