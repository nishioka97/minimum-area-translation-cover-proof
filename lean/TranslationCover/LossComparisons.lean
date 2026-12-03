import TranslationCover.ChordLossCalculus

/-! # Monotonicity and paired concavity of the actual weighted chord loss -/

namespace TranslationCover.LossShape

open TranslationCover.Certificate TranslationCover.Profile Set MeasureTheory

noncomputable section

theorem density_half : centralDensity ((1 : ℝ) / 2) = 1 := by
  rw [centralDensity_left _ le_rfl]
  unfold rhoLeft
  have hb : 0 < centralB := lt_trans (by norm_num) half_lt_centralB
  have hs : Real.sqrt ((1 : ℝ) / 2 * (2 - 1 / 2)) = centralB := by
    rw [show (1 : ℝ) / 2 * (2 - 1 / 2) = centralB ^ 2 by nlinarith [centralB_sq], Real.sqrt_sq hb.le]
  rw [hs]
  field_simp
  <;> nlinarith

theorem density_le_one (x : ℝ) (hx : x ∈ Icc centralC centralB) :
    centralDensity x ≤ 1 := by
  by_cases hh : x ≤ (1 : ℝ) / 2
  · rw [← density_half]
    exact density_monotone_half ⟨hx.1, hh⟩ ⟨centralC_lt_half.le, le_rfl⟩ hh
  · have h : centralDensity (1 - x) ≤ centralDensity ((1 : ℝ) / 2) := density_monotone_half
      ⟨by unfold centralC; linarith [hx.2], by linarith⟩
      ⟨centralC_lt_half.le, le_rfl⟩ (by linarith)
    simpa only [centralDensity_reflection, density_half] using h

theorem rhoExtended_bounds (x : ℝ) : 0 ≤ rhoExtended x ∧ rhoExtended x ≤ 1 := by
  have hx : max centralC (min centralB x) ∈ Icc centralC centralB :=
    ⟨le_max_left _ _, max_le (centralC_lt_half.le.trans half_lt_centralB.le) (min_le_left _ _)⟩
  exact ⟨density_nonneg _ hx, density_le_one _ hx⟩

theorem lossSlope_bounds (v : ℝ) : 0 ≤ lossSlope v ∧ lossSlope v ≤ 1 / 2 := by
  have hf : Continuous (fun t : ℝ => t * rhoExtended (centralC + (v - centralC) * t)) := by fun_prop
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num)
      (fun t ht => mul_nonneg ht.1 (rhoExtended_bounds _).1)
  · have hi := intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ 1 by norm_num)
      (hf.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
      (fun t ht => mul_le_of_le_one_right ht.1 (rhoExtended_bounds _).2)
    have hid : (∫ t in (0 : ℝ)..1, t) = (1 : ℝ) / 2 := by
      simpa using affine_integral 0 1 0 1
    change (∫ t in (0 : ℝ)..1, t * rhoExtended (centralC + (v - centralC) * t)) ≤ _
    simpa only [id_eq, hid] using hi

theorem affine_parameter_mem (v t : ℝ) (hv : v ∈ Icc centralC centralB)
    (ht : t ∈ Icc (0 : ℝ) 1) : centralC + (v - centralC) * t ∈ Icc centralC centralB := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hv.1) ht.1]
  · nlinarith [hv.2, mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr ht.2)]

theorem lossSlope_mono_half : MonotoneOn lossSlope (Icc centralC ((1 : ℝ) / 2)) := by
  intro u hu v hv huv
  apply intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
    ((show Continuous (fun t : ℝ => t * rhoExtended (centralC + (u - centralC) * t)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => t * rhoExtended (centralC + (v - centralC) * t)) by fun_prop).intervalIntegrable _ _)
  intro t ht
  have htu := affine_parameter_mem u t ⟨hu.1, hu.2.trans half_lt_centralB.le⟩ ht
  have htv := affine_parameter_mem v t ⟨hv.1, hv.2.trans half_lt_centralB.le⟩ ht
  rw [rhoExtended_agrees _ htu, rhoExtended_agrees _ htv]
  apply mul_le_mul_of_nonneg_left _ ht.1
  apply density_monotone_half
  · exact ⟨htu.1, by nlinarith [hu.2, mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr ht.2)]⟩
  · exact ⟨htv.1, by nlinarith [hv.2, mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr ht.2)]⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr huv) ht.1]

theorem lossNormalized_monotone : MonotoneOn lossNormalized (Icc centralC centralB) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_lossNormalized.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (lossNormalized_hasDerivAt x hx.1.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(lossNormalized_hasDerivAt x hx.1.ne').deriv]
    exact (lossSlope_bounds x).1

theorem lossNormalized_lipschitz (u v : ℝ) (huc : centralC ≤ u) (huv : u ≤ v)
    (hvb : v ≤ centralB) : lossNormalized v - lossNormalized u ≤ (v - u) / 2 := by
  have ha : AntitoneOn (fun x : ℝ => lossNormalized x - x / 2) (Icc centralC centralB) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((continuous_lossNormalized.sub (continuous_id.div_const 2)).continuousOn)
    · intro x hx
      rw [interior_Icc] at hx
      exact ((lossNormalized_hasDerivAt x hx.1.ne').sub ((hasDerivAt_id x).div_const 2)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [((lossNormalized_hasDerivAt x hx.1.ne').sub ((hasDerivAt_id x).div_const 2)).deriv]
      linarith [(lossSlope_bounds x).2]
  have hh := ha ⟨huc, huv.trans hvb⟩ ⟨huc.trans huv, hvb⟩ huv
  linarith

theorem lossNormalized_convex_half : ConvexOn ℝ (Icc centralC ((1 : ℝ) / 2)) lossNormalized := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) continuous_lossNormalized.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (lossNormalized_hasDerivAt x hx.1.ne').differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [(lossNormalized_hasDerivAt x hx.1.ne').deriv,
      (lossNormalized_hasDerivAt y hy.1.ne').deriv]
    exact lossSlope_mono_half ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

theorem paired_density_decrease (u v t : ℝ) (hu : centralC ≤ u)
    (huv : u + v ≤ 1) (ht : 0 ≤ t) (hvt : centralC ≤ v - t) :
    centralDensity (v - t) - centralDensity (u + t) ≤
      centralDensity v - centralDensity u := by
  have h := concave_increment_antitone centralDensity centralC centralB u (1 - v) t
    density_concave hu (by linarith) ht (by unfold centralC at hvt; linarith)
  have hi : 1 - v + t = 1 - (v - t) := by ring
  rw [hi, centralDensity_reflection, centralDensity_reflection] at h
  linarith

theorem paired_lossSlope_antitone (δ : ℝ) (hδ : 0 ≤ δ) :
    AntitoneOn (fun m : ℝ => lossSlope (1 - m) - lossSlope (m - δ))
      (Icc (centralC + δ) ((1 : ℝ) / 2)) := by
  intro m hm n hn hmn
  have hmc : centralC ≤ m := by linarith [hm.1]
  have hnc : centralC ≤ n := hmc.trans hmn
  have hmi : m - δ ∈ Icc centralC centralB := ⟨by linarith [hm.1], by linarith [hm.2, half_lt_centralB]⟩
  have hni : n - δ ∈ Icc centralC centralB := ⟨by linarith [hn.1], by linarith [hn.2, half_lt_centralB]⟩
  have hmr : 1 - m ∈ Icc centralC centralB := ⟨by linarith [hm.2, centralC_lt_half], by unfold centralC at hmc; linarith⟩
  have hnr : 1 - n ∈ Icc centralC centralB := ⟨by linarith [hn.2, centralC_lt_half], by unfold centralC at hnc; linarith⟩
  have hcont (v : ℝ) : Continuous (fun t : ℝ => t * rhoExtended (centralC + (v - centralC) * t)) := by fun_prop
  simp only [lossSlope]
  rw [← intervalIntegral.integral_sub ((hcont _).intervalIntegrable _ _) ((hcont _).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub ((hcont _).intervalIntegrable _ _) ((hcont _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
    (((hcont _).sub (hcont _)).intervalIntegrable _ _)
    (((hcont _).sub (hcont _)).intervalIntegrable _ _)
  intro t ht
  rw [rhoExtended_agrees _ (affine_parameter_mem _ t hnr ht),
    rhoExtended_agrees _ (affine_parameter_mem _ t hni ht),
    rhoExtended_agrees _ (affine_parameter_mem _ t hmr ht),
    rhoExtended_agrees _ (affine_parameter_mem _ t hmi ht)]
  have hp := paired_density_decrease
    (centralC + (m - δ - centralC) * t)
    (centralC + (1 - m - centralC) * t)
    ((n - m) * t)
    (affine_parameter_mem _ t hmi ht).1
    (by nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * centralC by linarith [centralC_lt_half]) (sub_nonneg.mpr ht.2), mul_nonneg hδ ht.1])
    (mul_nonneg (sub_nonneg.mpr hmn) ht.1)
    (by have hh := (affine_parameter_mem _ t hnr ht).1; nlinarith)
  have he1 : centralC + (1 - m - centralC) * t - (n - m) * t =
      centralC + (1 - n - centralC) * t := by ring
  have he2 : centralC + (m - δ - centralC) * t + (n - m) * t =
      centralC + (n - δ - centralC) * t := by ring
  rw [he1, he2] at hp
  nlinarith [mul_le_mul_of_nonneg_left hp ht.1]

def plateauIntegral (m δ : ℝ) : ℝ :=
  centralMass - lossNormalized (m - δ) - lossNormalized (1 - m)

theorem plateauIntegral_hasDerivAt (m δ : ℝ)
    (hm : m - δ ≠ centralC) (hmr : 1 - m ≠ centralC) :
    HasDerivAt (fun x => plateauIntegral x δ)
      (lossSlope (1 - m) - lossSlope (m - δ)) m := by
  have hl := (lossNormalized_hasDerivAt (m - δ) hm).comp m ((hasDerivAt_id m).sub_const δ)
  have hr := (lossNormalized_hasDerivAt (1 - m) hmr).comp m ((hasDerivAt_const m 1).sub (hasDerivAt_id m))
  convert ((hasDerivAt_const m centralMass).sub hl).sub hr using 1 <;>
    (try simp only [plateauIntegral, Function.comp_def, id_eq]) <;> ring

theorem plateauIntegral_concave (δ : ℝ) (hδ : 0 ≤ δ) :
    ConcaveOn ℝ (Icc (centralC + δ) ((1 : ℝ) / 2)) (fun m => plateauIntegral m δ) := by
  have hc : Continuous (fun m => plateauIntegral m δ) :=
    (continuous_const.sub (continuous_lossNormalized.comp (continuous_id.sub continuous_const))).sub
      (continuous_lossNormalized.comp (continuous_const.sub continuous_id))
  have hd (x : ℝ) (hx : x ∈ Ioo (centralC + δ) ((1 : ℝ) / 2)) :=
    plateauIntegral_hasDerivAt x δ (by linarith [hx.1]) (by linarith [hx.2, centralC_lt_half])
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hc.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    exact paired_lossSlope_antitone δ hδ ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

def peakMiddle (m : ℝ) : ℝ := (centralB - 1 / 2) / (centralB - m)

theorem peakMiddle_hasDerivAt (m : ℝ) (hm : m < centralB) :
    HasDerivAt peakMiddle ((centralB - 1 / 2) / (centralB - m) ^ 2) m := by
  unfold peakMiddle
  convert (hasDerivAt_const m (centralB - 1 / 2)).div
    ((hasDerivAt_const m centralB).sub (hasDerivAt_id m)) (by simpa using sub_ne_zero.mpr hm.ne') using 1 <;>
    simp only [id_eq] <;> ring

theorem peakMiddle_convex : ConvexOn ℝ (Icc centralC ((1 : ℝ) / 2)) peakMiddle := by
  have hd (x : ℝ) (hx : x ∈ Icc centralC ((1 : ℝ) / 2)) :=
    peakMiddle_hasDerivAt x (hx.2.trans_lt half_lt_centralB)
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (by intro x hx; exact (hd x hx).continuousAt.continuousWithinAt)
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv, (hd y ⟨hy.1.le, hy.2.le⟩).deriv]
    apply div_le_div_of_nonneg_left (by linarith [half_lt_centralB])
      (sq_pos_of_pos (by linarith [hy.2, half_lt_centralB]))
    nlinarith [sq_nonneg (y - x), mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ 2 * centralB - x - y by linarith [hx.2, hy.2, half_lt_centralB])]

end

end TranslationCover.LossShape
