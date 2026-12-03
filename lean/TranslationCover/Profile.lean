import TranslationCover.SymmetricDensity

/-!
# Concave plateau profiles and the uniform central estimate

Concavity is used to derive actual pointwise chord and integral bounds.
Chebyshev's inequality is proved by integrating products of differences, and
is applied to the symmetrized profile and the actual density.  Both positions
of the plateau are included in the uniform central estimate.  The angular
surplus bounds are explicit hypotheses: their derivation from Reuleaux targets
is separate geometric work.  The stronger mixed estimate is also proved in
the left-peak case, but is not asserted for the other plateau positions.
-/

namespace TranslationCover.Profile

open TranslationCover.Certificate

noncomputable section

/-- Chebyshev's integral inequality, proved by integrating the nonnegative product of differences. -/
theorem integral_chebyshev (f g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfm : MonotoneOn f (Set.Icc a b)) (hgm : MonotoneOn g (Set.Icc a b)) :
    (∫ x in a..b, f x) * (∫ x in a..b, g x) ≤
      (b - a) * ∫ x in a..b, f x * g x := by
  have hf : IntervalIntegrable f MeasureTheory.volume a b := hfc.intervalIntegrable_of_Icc hab
  have hg : IntervalIntegrable g MeasureTheory.volume a b := hgc.intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun x => f x * g x) MeasureTheory.volume a b :=
    (hfc.mul hgc).intervalIntegrable_of_Icc hab
  have heval (x : ℝ) : (∫ y in a..b, (f x - f y) * (g x - g y)) =
      (b - a) * (f x * g x) + (∫ y in a..b, f y * g y) -
        (∫ y in a..b, g y) * f x - (∫ y in a..b, f y) * g x := by
    calc
      (∫ y in a..b, (f x - f y) * (g x - g y)) =
          ∫ y in a..b, (f x * g x + f y * g y - f x * g y) - g x * f y := by
        apply intervalIntegral.integral_congr
        intro y _
        dsimp only
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub
          ((intervalIntegrable_const.add hfg).sub (hg.const_mul (f x))) (hf.const_mul (g x)),
          intervalIntegral.integral_sub (intervalIntegrable_const.add hfg) (hg.const_mul (f x)),
          intervalIntegral.integral_add intervalIntegrable_const hfg,
          intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        simp only [smul_eq_mul]
        ring
  have houter : (∫ x in a..b, ∫ y in a..b, (f x - f y) * (g x - g y)) =
      2 * (b - a) * (∫ y in a..b, f y * g y) -
        2 * (∫ y in a..b, f y) * (∫ y in a..b, g y) := by
    simp_rw [heval]
    rw [intervalIntegral.integral_sub
      (((hfg.const_mul (b - a)).add intervalIntegrable_const).sub
        (hf.const_mul (∫ y in a..b, g y))) (hg.const_mul (∫ y in a..b, f y)),
      intervalIntegral.integral_sub ((hfg.const_mul (b - a)).add intervalIntegrable_const)
        (hf.const_mul (∫ y in a..b, g y)),
      intervalIntegral.integral_add (hfg.const_mul (b - a)) intervalIntegrable_const,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul]
    ring
  have hnonneg : 0 ≤ ∫ x in a..b, ∫ y in a..b, (f x - f y) * (g x - g y) := by
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    apply intervalIntegral.integral_nonneg hab
    intro y hy
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hfm hx hy hxy)) (sub_nonpos.mpr (hgm hx hy hxy))
    · exact mul_nonneg
        (sub_nonneg.mpr (hfm hy hx hyx)) (sub_nonneg.mpr (hgm hy hx hyx))
  rw [houter] at hnonneg
  linarith

theorem concave_secant_lower (F : ℝ → ℝ) (a b x : ℝ)
    (hconc : ConcaveOn ℝ (Set.Icc a b) F) (hab : a < b)
    (hx : x ∈ Set.Icc a b) :
    ((b - x) * F a + (x - a) * F b) / (b - a) ≤ F x := by
  have hden : 0 < b - a := sub_pos.mpr hab
  have hα : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [hx.2]) hden.le
  have hβ : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) hden.le
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp
  have harg : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
    field_simp
    <;> ring
  have h := hconc.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab.le⟩)
    (show b ∈ Set.Icc a b from ⟨hab.le, le_rfl⟩) hα hβ hsum
  simp only [smul_eq_mul, harg] at h
  convert h using 1 <;> ring

theorem affine_integral (p q a b : ℝ) :
    (∫ x in a..b, p + q * x) = (b - a) * p + q * (b ^ 2 - a ^ 2) / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => p * y + q / 2 * y ^ 2) (p + q * x) x := by
    convert ((hasDerivAt_id x).const_mul p).add
      ((hasDerivAt_pow 2 x).const_mul (q / 2)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x : ℝ => p + q * x)).intervalIntegrable a b)]
  ring

/-- The trapezoid is below the integral of a continuous concave function. -/
theorem concave_integral_lower (F : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn F (Set.Icc a b)) (hconc : ConcaveOn ℝ (Set.Icc a b) F) :
    (b - a) * (F a + F b) / 2 ≤ ∫ x in a..b, F x := by
  rcases hab.eq_or_lt with heq | hab
  · subst b
    simp
  have hden : 0 < b - a := sub_pos.mpr hab
  have hc : Continuous (fun x : ℝ => ((b - x) * F a + (x - a) * F b) / (b - a)) := by
    fun_prop
  have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab.le
    (hc.intervalIntegrable a b) (hcont.intervalIntegrable_of_Icc hab.le)
    (fun x hx => concave_secant_lower F a b x hconc hab hx)
  have hvalue : (∫ x in a..b, ((b - x) * F a + (x - a) * F b) / (b - a)) =
      (b - a) * (F a + F b) / 2 := by
    calc
      (∫ x in a..b, ((b - x) * F a + (x - a) * F b) / (b - a)) =
          ∫ x in a..b, (b * F a - a * F b) / (b - a) + (F b - F a) / (b - a) * x := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only
        ring
      _ = (b - a) * (F a + F b) / 2 := by
        rw [affine_integral]
        field_simp [hden.ne']
        <;> ring
  rw [hvalue] at hm
  exact hm

/-- Two points at height one force the area of the plateau and its two chords. -/
theorem plateau_integral_lower (F : ℝ → ℝ) (a l r b : ℝ)
    (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b)
    (hcont : ContinuousOn F (Set.Icc a b)) (hconc : ConcaveOn ℝ (Set.Icc a b) F)
    (hFa : 0 ≤ F a) (hFb : 0 ≤ F b) (hFl : F l = 1) (hFr : F r = 1) :
    (b - a + (r - l)) / 2 ≤ ∫ x in a..b, F x := by
  have h1 := concave_integral_lower F a l hal
    (hcont.mono (Set.Icc_subset_Icc le_rfl (hlr.trans hrb)))
    (hconc.subset (Set.Icc_subset_Icc le_rfl (hlr.trans hrb)) (convex_Icc a l))
  have h2 := concave_integral_lower F l r hlr
    (hcont.mono (Set.Icc_subset_Icc hal hrb))
    (hconc.subset (Set.Icc_subset_Icc hal hrb) (convex_Icc l r))
  have h3 := concave_integral_lower F r b hrb
    (hcont.mono (Set.Icc_subset_Icc (hal.trans hlr) le_rfl))
    (hconc.subset (Set.Icc_subset_Icc (hal.trans hlr) le_rfl) (convex_Icc r b))
  rw [hFl] at h1
  rw [hFl, hFr] at h2
  rw [hFr] at h3
  have hi1 : IntervalIntegrable F MeasureTheory.volume a l :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl (hlr.trans hrb))).intervalIntegrable_of_Icc hal
  have hi2 : IntervalIntegrable F MeasureTheory.volume l r :=
    (hcont.mono (Set.Icc_subset_Icc hal hrb)).intervalIntegrable_of_Icc hlr
  have hi3 : IntervalIntegrable F MeasureTheory.volume r b :=
    (hcont.mono (Set.Icc_subset_Icc (hal.trans hlr) le_rfl)).intervalIntegrable_of_Icc hrb
  have hs1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
  have hn1 := mul_nonneg (sub_nonneg.mpr hal) hFa
  have hn2 := mul_nonneg (sub_nonneg.mpr hrb) hFb
  nlinarith

theorem density_nonneg (x : ℝ) (hx : x ∈ Set.Icc centralC centralB) :
    0 ≤ centralDensity x := by
  let y := min x (1 - x)
  have hyc : centralC ≤ y := by
    apply le_min hx.1
    unfold centralC
    linarith [hx.2]
  have hyhalf : y ≤ (1 : ℝ) / 2 := by
    by_cases h : x ≤ (1 : ℝ) / 2
    · exact (min_le_left x (1 - x)).trans h
    · exact (min_le_right x (1 - x)).trans (by linarith)
  have hy : 0 < y := centralC_pos.trans_le hyc
  have hrad : 0 < y * (2 - y) := mul_pos hy (by linarith)
  have hs : 0 < Real.sqrt (y * (2 - y)) := Real.sqrt_pos.mpr hrad
  have hfactor :
      ((3 : ℝ) / 2 * Real.sqrt (y * (2 - y))) ^ 2 -
        (centralB * (1 - y)) ^ 2 = 3 * (y - centralC) * (1 + centralB - y) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad.le, centralB_sq]
    unfold centralC
    nlinarith [centralB_sq]
  have hdiff : 0 ≤ ((3 : ℝ) / 2 * Real.sqrt (y * (2 - y))) ^ 2 -
      (centralB * (1 - y)) ^ 2 := by
    rw [hfactor]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hyc))
      (by linarith [half_lt_centralB])
  have hle : centralB * (1 - y) ≤ (3 : ℝ) / 2 * Real.sqrt (y * (2 - y)) :=
    le_of_sq_le_sq (by linarith) (by positivity)
  have hdiv := (div_le_iff₀ hs).mpr hle
  change 0 ≤ rhoLeft centralB y
  unfold rhoLeft
  linarith

theorem concave_chord_from_peak (F : ℝ → ℝ)
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) centralB) F)
    (m x : ℝ) (hm0 : 0 ≤ m) (hmc : m < centralC)
    (hx : x ∈ Set.Icc centralC centralB) (hFm : F m = 1) (hFb : 0 ≤ F centralB) :
    (centralB - x) / (centralB - m) ≤ F x := by
  have hmb : m < centralB := hmc.trans (centralC_lt_half.trans half_lt_centralB)
  have hden : 0 < centralB - m := sub_pos.mpr hmb
  have ha : 0 ≤ (centralB - x) / (centralB - m) := div_nonneg (by linarith [hx.2]) hden.le
  have hb : 0 ≤ (x - m) / (centralB - m) := div_nonneg (by linarith [hx.1]) hden.le
  have hab : (centralB - x) / (centralB - m) + (x - m) / (centralB - m) = 1 := by
    field_simp
  have key := hconc.2 (show m ∈ Set.Icc (0 : ℝ) centralB from ⟨hm0, hmb.le⟩)
    (show centralB ∈ Set.Icc (0 : ℝ) centralB from ⟨by linarith [half_lt_centralB], le_rfl⟩)
    ha hb hab
  have harg : (centralB - x) / (centralB - m) * m +
      (x - m) / (centralB - m) * centralB = x := by
    field_simp
    <;> ring
  simp only [smul_eq_mul, harg, hFm, mul_one] at key
  have hnonneg := mul_nonneg hb hFb
  linarith

theorem left_peak_weighted_integral (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (0 : ℝ) centralB))
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) centralB) F)
    (m : ℝ) (hm0 : 0 ≤ m) (hmc : m < centralC)
    (hFm : F m = 1) (hFb : 0 ≤ F centralB) :
    centralMass * (centralB - 1 / 2) / (centralB - m) ≤
      ∫ x in centralC..centralB, F x * centralDensity x := by
  have hcb := centralC_lt_half.le.trans half_lt_centralB.le
  have hFJ := hcont.mono (Set.Icc_subset_Icc centralC_pos.le le_rfl)
  have hlower : ContinuousOn (fun x : ℝ => (centralB - x) / (centralB - m))
      (Set.Icc centralC centralB) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hcb
    ((hlower.mul centralDensity_continuousOn).intervalIntegrable_of_Icc hcb)
    ((hFJ.mul centralDensity_continuousOn).intervalIntegrable_of_Icc hcb)
    (fun x hx => mul_le_mul_of_nonneg_right
      (concave_chord_from_peak F hconc m x hm0 hmc hx hFm hFb) (density_nonneg x hx))
  have heval : (∫ x in centralC..centralB,
      (centralB - x) / (centralB - m) * centralDensity x) =
      centralMass * (centralB - 1 / 2) / (centralB - m) := by
    simp_rw [div_mul_eq_mul_div]
    rw [intervalIntegral.integral_div, centralDensity_weighted_integral]
  rw [heval] at hmono
  exact hmono

/-- The strengthened profile estimate in the left-peak case, before rounding. -/
theorem left_peak_surplus_bound (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (0 : ℝ) centralB))
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) centralB) F)
    (m δ R : ℝ) (hm0 : 0 ≤ m) (hmc : m < centralC)
    (hFm : F m = 1) (hFb : 0 ≤ F centralB)
    (hR : min m δ + (2 * centralB - 1 / 2) * (centralC - m) / (centralB - m) ≤ R) :
    centralMass / 2 + min centralC δ ≤
      (∫ x in centralC..centralB, F x * centralDensity x) + R := by
  have hmb : m < centralB := hmc.trans (centralC_lt_half.trans half_lt_centralB)
  have hden : 0 < centralB - m := sub_pos.mpr hmb
  have hi := left_peak_weighted_integral F hcont hconc m hm0 hmc hFm hFb
  have hidentity :
      centralMass * (centralB - 1 / 2) / (centralB - m) +
        (2 * centralB - 1 / 2) * (centralC - m) / (centralB - m) =
      centralMass / 2 + (centralC - m) / (centralB - m) := by
    field_simp [hden.ne']
    unfold centralMass centralC
    nlinarith [centralB_sq]
  have hden1 : centralB - m ≤ 1 := by
    have hb := centralB_bracket.2
    norm_num [bUpper] at hb
    linarith
  have hquot : centralC - m ≤ (centralC - m) / (centralB - m) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith [sub_pos.mpr hmc]
  have hmin : min centralC δ ≤ centralC - m + min m δ := by
    by_cases h : m ≤ δ
    · rw [min_eq_left h]
      have := min_le_left centralC δ
      linarith
    · rw [min_eq_right (le_of_not_ge h)]
      have := min_le_right centralC δ
      linarith
  linarith

/-- The rational uniform coefficient follows in the entire `m < c` branch. -/
theorem uniform_central_of_left_peak (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (0 : ℝ) centralB))
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) centralB) F)
    (m d R h I1 : ℝ) (hm0 : 0 ≤ m) (hmc : m < centralC)
    (hd0 : 0 ≤ d) (hdu : d ≤ (3 : ℝ) / 10) (hh : 0 ≤ h)
    (hFm : F m = 1) (hFb : 0 ≤ F centralB)
    (hR : min m d + (2 * centralB - 1 / 2) * (centralC - m) / (centralB - m) ≤ R)
    (hretained : h * ((∫ x in centralC..centralB, F x * centralDensity x) + R) ≤ I1) :
    ((29 : ℝ) / 125 + 3 / 10 * d) * h ≤ I1 := by
  have hprofile := left_peak_surplus_bound F hcont hconc m d R hm0 hmc hFm hFb hR
  have hmass : (29 : ℝ) / 125 ≤ centralMass / 2 := by
    have hb := centralB_bracket.1
    norm_num [bLower] at hb
    unfold centralMass
    linarith
  have hmin : (3 : ℝ) / 10 * d ≤ min centralC d := by
    apply le_min
    · have hc := centralC_bracket.1
      norm_num [cLower, bUpper] at hc
      linarith
    · linarith
  have hcoeff : (29 : ℝ) / 125 + 3 / 10 * d ≤
      (∫ x in centralC..centralB, F x * centralDensity x) + R := by linarith
  exact (mul_le_mul_of_nonneg_right hcoeff hh).trans (by simpa [mul_comm] using hretained)

/-- The mixed coefficient is also available in this branch for `δ ≤ 1/6`. -/
theorem mixed_central_of_left_peak (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (0 : ℝ) centralB))
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) centralB) F)
    (m δ R h I1 T : ℝ) (hm0 : 0 ≤ m) (hmc : m < centralC)
    (hδ0 : 0 ≤ δ) (hδu : δ ≤ (1 : ℝ) / 6) (hh : 0 ≤ h)
    (hFm : F m = 1) (hFb : 0 ≤ F centralB) (hFmid : F ((1 : ℝ) / 2) ≤ 1)
    (hT : T - 1 = h * F ((1 : ℝ) / 2))
    (hR : min m δ + (2 * centralB - 1 / 2) * (centralC - m) / (centralB - m) ≤ R)
    (hretained : h * ((∫ x in centralC..centralB, F x * centralDensity x) + R) ≤ I1) :
    ((29 : ℝ) / 250 + 3 / 5 * δ) * h + 29 / 250 * (T - 1) ≤ I1 := by
  have hprofile := left_peak_surplus_bound F hcont hconc m δ R hm0 hmc hFm hFb hR
  have hmass : (29 : ℝ) / 125 ≤ centralMass / 2 := by
    have hb := centralB_bracket.1
    norm_num [bLower] at hb
    unfold centralMass
    linarith
  have hmin : (3 : ℝ) / 5 * δ ≤ min centralC δ := by
    apply le_min
    · have hc := centralC_bracket.1
      norm_num [cLower, bUpper] at hc
      linarith
    · linarith
  have hcoeff : (29 : ℝ) / 250 + 3 / 5 * δ + 29 / 250 * F ((1 : ℝ) / 2) ≤
      (∫ x in centralC..centralB, F x * centralDensity x) + R := by linarith
  have hscaled := (mul_le_mul_of_nonneg_left hcoeff hh).trans hretained
  rw [hT]
  nlinarith [hscaled]

theorem density_monotone_half :
    MonotoneOn centralDensity (Set.Icc centralC ((1 : ℝ) / 2)) := by
  intro x hx y hy hxy
  have hx0 := centralC_pos.trans_le hx.1
  have hy0 := centralC_pos.trans_le hy.1
  have hxr : 0 < x * (2 - x) := mul_pos hx0 (by linarith [hx.2])
  have hyr : 0 < y * (2 - y) := mul_pos hy0 (by linarith [hy.2])
  have hxs := Real.sqrt_pos.mpr hxr
  have hys := Real.sqrt_pos.mpr hyr
  have hid : ((1 - x) * Real.sqrt (y * (2 - y))) ^ 2 -
      ((1 - y) * Real.sqrt (x * (2 - x))) ^ 2 = (y - x) * (2 - x - y) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hxr.le, Real.sq_sqrt hyr.le]
    ring
  have hdiff : 0 ≤ ((1 - x) * Real.sqrt (y * (2 - y))) ^ 2 -
      ((1 - y) * Real.sqrt (x * (2 - x))) ^ 2 := by
    rw [hid]
    exact mul_nonneg (sub_nonneg.mpr hxy) (by linarith [hx.2, hy.2])
  have hcross : (1 - y) * Real.sqrt (x * (2 - x)) ≤
      (1 - x) * Real.sqrt (y * (2 - y)) :=
    le_of_sq_le_sq (by linarith) (mul_nonneg (by linarith [hx.2]) hys.le)
  have hr := (div_le_div_iff₀ hys hxs).mpr hcross
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ centralB by linarith [half_lt_centralB])
  rw [centralDensity_left x hx.2, centralDensity_left y hy.2]
  unfold rhoLeft
  simp only [mul_div_assoc]
  linarith

def symmetrizedProfile (F : ℝ → ℝ) (x : ℝ) : ℝ := (F x + F (1 - x)) / 2

theorem symmetrizedProfile_monotone (F : ℝ → ℝ)
    (hconc : ConcaveOn ℝ (Set.Icc centralC centralB) F) :
    MonotoneOn (symmetrizedProfile F) (Set.Icc centralC ((1 : ℝ) / 2)) := by
  intro x hx y hy hxy
  by_cases hxeq : x = (1 : ℝ) / 2
  · have hyeq : y = (1 : ℝ) / 2 := by linarith [hy.2]
    rw [hxeq, hyeq]
  have hxx : x < 1 - x := by
    have hxh : x < (1 : ℝ) / 2 := lt_of_le_of_ne hx.2 hxeq
    linarith
  have hright : 1 - x ≤ centralB := by
    have hc := hx.1
    unfold centralC at hc
    linarith
  have hsub := hconc.subset (Set.Icc_subset_Icc hx.1 hright) (convex_Icc x (1 - x))
  have h1 := concave_secant_lower F x (1 - x) y hsub hxx ⟨hxy, by linarith [hy.2, hx.2]⟩
  have h2 := concave_secant_lower F x (1 - x) (1 - y) hsub hxx
    ⟨by linarith [hy.2, hx.2], by linarith⟩
  have hid :
      ((1 - x - y) * F x + (y - x) * F (1 - x)) / (1 - x - x) +
      ((1 - x - (1 - y)) * F x + (1 - y - x) * F (1 - x)) / (1 - x - x) =
      F x + F (1 - x) := by
    have hden : 1 - x - x ≠ 0 := by linarith
    field_simp [hden]
    <;> ring
  unfold symmetrizedProfile
  linarith

theorem integral_symmetrize_half (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Icc centralC centralB)) :
    (∫ x in centralC..((1 : ℝ) / 2), f x + f (1 - x)) =
      ∫ x in centralC..centralB, f x := by
  have hiL : IntervalIntegrable f MeasureTheory.volume centralC ((1 : ℝ) / 2) :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl half_lt_centralB.le)).intervalIntegrable_of_Icc centralC_lt_half.le
  have hiR : IntervalIntegrable f MeasureTheory.volume ((1 : ℝ) / 2) centralB :=
    (hcont.mono (Set.Icc_subset_Icc centralC_lt_half.le le_rfl)).intervalIntegrable_of_Icc half_lt_centralB.le
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hiRef : IntervalIntegrable (fun x => f (1 - x)) MeasureTheory.volume centralC ((1 : ℝ) / 2) := by
    simpa only [one_sub_centralB, hhalf] using (hiR.comp_sub_left 1).symm
  have href := intervalIntegral.integral_comp_sub_left
    (a := centralC) (b := (1 : ℝ) / 2) f 1
  simp only [one_sub_centralC, hhalf] at href
  rw [intervalIntegral.integral_add hiL hiRef, href]
  exact intervalIntegral.integral_add_adjacent_intervals hiL hiR

theorem weighted_chebyshev (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc centralC centralB))
    (hconc : ConcaveOn ℝ (Set.Icc centralC centralB) F) :
    centralMass / (centralB - centralC) * (∫ x in centralC..centralB, F x) ≤
      ∫ x in centralC..centralB, F x * centralDensity x := by
  have hreflect : ContinuousOn (fun x => F (1 - x)) (Set.Icc centralC ((1 : ℝ) / 2)) := by
    apply hcont.comp (by fun_prop)
    intro x hx
    constructor
    · linarith [hx.2, centralC_lt_half]
    · have hc := hx.1
      unfold centralC at hc
      linarith
  have hFleft := hcont.mono (Set.Icc_subset_Icc le_rfl half_lt_centralB.le)
  have hG : ContinuousOn (symmetrizedProfile F) (Set.Icc centralC ((1 : ℝ) / 2)) :=
    (hFleft.add hreflect).div_const 2
  have hρ := centralDensity_continuousOn.mono (Set.Icc_subset_Icc le_rfl half_lt_centralB.le)
  have hcheb := integral_chebyshev (symmetrizedProfile F) centralDensity centralC ((1 : ℝ) / 2)
    centralC_lt_half.le hG hρ (symmetrizedProfile_monotone F hconc) density_monotone_half
  have hGint : (∫ x in centralC..((1 : ℝ) / 2), symmetrizedProfile F x) =
      (∫ x in centralC..centralB, F x) / 2 := by
    unfold symmetrizedProfile
    rw [intervalIntegral.integral_div, integral_symmetrize_half F hcont]
  have hρint : (∫ x in centralC..((1 : ℝ) / 2), centralDensity x) = centralMass / 2 := by
    have he := integral_symmetrize_half centralDensity centralDensity_continuousOn
    simp_rw [centralDensity_reflection, ← two_mul] at he
    rw [intervalIntegral.integral_const_mul, centralDensity_mass] at he
    linarith
  have hGρint : (∫ x in centralC..((1 : ℝ) / 2), symmetrizedProfile F x * centralDensity x) =
      (∫ x in centralC..centralB, F x * centralDensity x) / 2 := by
    calc
      (∫ x in centralC..((1 : ℝ) / 2), symmetrizedProfile F x * centralDensity x) =
          ∫ x in centralC..((1 : ℝ) / 2),
            (F x * centralDensity x + F (1 - x) * centralDensity (1 - x)) / 2 := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only [symmetrizedProfile]
        rw [centralDensity_reflection]
        ring
      _ = (∫ x in centralC..centralB, F x * centralDensity x) / 2 := by
        rw [intervalIntegral.integral_div,
          integral_symmetrize_half (fun x => F x * centralDensity x) (hcont.mul centralDensity_continuousOn)]
  rw [hGint, hρint, hGρint] at hcheb
  have hlen : centralB - centralC = 2 * ((1 : ℝ) / 2 - centralC) := by
    unfold centralC
    ring
  have hlenpos : 0 < centralB - centralC := by linarith [centralC_lt_half, half_lt_centralB]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hlenpos).mpr
  rw [hlen]
  nlinarith [hcheb]

def densitySlope : ℝ := centralMass / (2 * (centralB - centralC))

theorem density_coefficient_bounds :
    (29 : ℝ) / 125 ≤ centralMass / 2 ∧ (3 : ℝ) / 10 ≤ densitySlope ∧ densitySlope ≤ 1 := by
  have hb := centralB_bracket.1
  norm_num [bLower] at hb
  have hlen : 0 < 2 * (centralB - centralC) := by linarith [centralC_lt_half, half_lt_centralB]
  refine ⟨?_, ?_, ?_⟩
  · unfold centralMass
    linarith
  · unfold densitySlope
    apply (le_div_iff₀ hlen).mpr
    unfold centralMass centralC
    linarith
  · unfold densitySlope
    apply (div_le_iff₀ hlen).mpr
    unfold centralMass centralC
    linarith

theorem plateau_weighted_lower (F : ℝ → ℝ) (l r : ℝ)
    (hcl : centralC ≤ l) (hlr : l ≤ r) (hrb : r ≤ centralB)
    (hcont : ContinuousOn F (Set.Icc centralC centralB))
    (hconc : ConcaveOn ℝ (Set.Icc centralC centralB) F)
    (hFc : 0 ≤ F centralC) (hFb : 0 ≤ F centralB) (hFl : F l = 1) (hFr : F r = 1) :
    centralMass / 2 + densitySlope * (r - l) ≤
      ∫ x in centralC..centralB, F x * centralDensity x := by
  have hi := plateau_integral_lower F centralC l r centralB hcl hlr hrb hcont hconc hFc hFb hFl hFr
  have hw := weighted_chebyshev F hcont hconc
  have hlen : 0 < centralB - centralC := by linarith [centralC_lt_half, half_lt_centralB]
  have hM : 0 ≤ centralMass := by linarith [density_coefficient_bounds.1]
  have hscaled := mul_le_mul_of_nonneg_left hi (div_nonneg hM hlen.le)
  have hid : centralMass / (centralB - centralC) * (centralB - centralC + (r - l)) / 2 =
      centralMass / 2 + densitySlope * (r - l) := by
    unfold densitySlope
    field_simp [hlen.ne']
    <;> ring
  have hscaled' : centralMass / 2 + densitySlope * (r - l) ≤
      centralMass / (centralB - centralC) * (∫ x in centralC..centralB, F x) := by
    rw [← hid]
    nlinarith [hscaled]
  exact hscaled'.trans hw

/-- The complementary `m >= c` branch uses the actual concave profile and plateau. -/
theorem inside_peak_surplus_bound (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc centralC centralB))
    (hconc : ConcaveOn ℝ (Set.Icc centralC centralB) F)
    (m d R : ℝ) (hcm : centralC ≤ m) (hmb : m ≤ centralB)
    (hd0 : 0 ≤ d) (hdu : d ≤ (3 : ℝ) / 10)
    (hFc : 0 ≤ F centralC) (hFb : 0 ≤ F centralB)
    (hP : ∀ x ∈ Set.Icc (max 0 (m - d)) m, F x = 1)
    (hR : max 0 (centralC - max 0 (m - d)) ≤ R) :
    (29 : ℝ) / 125 + 3 / 10 * d ≤
      (∫ x in centralC..centralB, F x * centralDensity x) + R := by
  have hm0 : 0 ≤ m := centralC_pos.le.trans hcm
  have hFm : F m = 1 := hP m ⟨max_le hm0 (by linarith), le_rfl⟩
  by_cases hdm : d ≤ m
  · let l := max centralC (m - d)
    have hcl : centralC ≤ l := le_max_left _ _
    have hzl : m - d ≤ l := le_max_right _ _
    have hlm : l ≤ m := max_le hcm (by linarith)
    have hFl : F l = 1 := hP l ⟨max_le (centralC_pos.le.trans hcl) hzl, hlm⟩
    have hi := plateau_weighted_lower F l m hcl hlm hmb hcont hconc hFc hFb hFl hFm
    have hRepr : max 0 (centralC - max 0 (m - d)) = d - (m - l) := by
      rw [max_eq_right (sub_nonneg.mpr hdm)]
      by_cases hzc : m - d ≤ centralC
      · dsimp [l]
        rw [max_eq_left hzc, max_eq_right (by linarith)]
        ring
      · dsimp [l]
        rw [max_eq_right (le_of_not_ge hzc), max_eq_left (by linarith)]
        ring
    rw [hRepr] at hR
    have hrest : 0 ≤ d - (m - l) := by linarith
    have hgain := mul_nonneg (sub_nonneg.mpr density_coefficient_bounds.2.2) hrest
    have hgain2 := mul_nonneg (sub_nonneg.mpr density_coefficient_bounds.2.1) hd0
    nlinarith [density_coefficient_bounds.1]
  · have hmD : m - d ≤ 0 := by linarith
    have hR' : centralC ≤ R := by
      simpa only [max_eq_left hmD, sub_zero, max_eq_right centralC_pos.le] using hR
    have hi := plateau_weighted_lower F m m hcm le_rfl hmb hcont hconc hFc hFb hFm hFm
    simp only [sub_self, mul_zero, add_zero] at hi
    have hcd : (3 : ℝ) / 10 * d ≤ centralC := by
      have hc := centralC_bracket.1
      norm_num [cLower, bUpper] at hc
      linarith
    linarith [density_coefficient_bounds.1]

/-- The uniform central estimate follows from an actual concave plateau profile and
the explicit surplus bounds for its two possible positions. -/
theorem uniform_central_from_profile (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (0 : ℝ) centralB))
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) centralB) F)
    (m d R h I1 : ℝ) (hm0 : 0 ≤ m) (hmb : m ≤ centralB)
    (hd0 : 0 ≤ d) (hdu : d ≤ (3 : ℝ) / 10) (hh : 0 ≤ h)
    (hFc : 0 ≤ F centralC) (hFb : 0 ≤ F centralB)
    (hP : ∀ x ∈ Set.Icc (max 0 (m - d)) m, F x = 1)
    (hRleft : m < centralC →
      min m d + (2 * centralB - 1 / 2) * (centralC - m) / (centralB - m) ≤ R)
    (hRinside : centralC ≤ m → max 0 (centralC - max 0 (m - d)) ≤ R)
    (hretained : h * ((∫ x in centralC..centralB, F x * centralDensity x) + R) ≤ I1) :
    ((29 : ℝ) / 125 + 3 / 10 * d) * h ≤ I1 := by
  by_cases hmc : m < centralC
  · have hFm : F m = 1 := hP m ⟨max_le hm0 (by linarith), le_rfl⟩
    exact uniform_central_of_left_peak F hcont hconc m d R h I1 hm0 hmc
      hd0 hdu hh hFm hFb (hRleft hmc) hretained
  · have hcm : centralC ≤ m := le_of_not_gt hmc
    have hi := inside_peak_surplus_bound F
      (hcont.mono (Set.Icc_subset_Icc centralC_pos.le le_rfl))
      (hconc.subset (Set.Icc_subset_Icc centralC_pos.le le_rfl) (convex_Icc centralC centralB))
      m d R hcm hmb hd0 hdu hFc hFb hP (hRinside hcm)
    exact (mul_le_mul_of_nonneg_right hi hh).trans (by simpa [mul_comm] using hretained)

end

end TranslationCover.Profile
