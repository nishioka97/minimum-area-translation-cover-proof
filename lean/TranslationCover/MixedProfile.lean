import TranslationCover.MixedRoofs

/-! # The central estimate retaining the middle section, for every plateau position -/

namespace TranslationCover.Profile

open TranslationCover.Certificate TranslationCover.LossShape Set MeasureTheory

noncomputable section

theorem mixed_normalized_from_profile (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Icc (0 : ℝ) centralB))
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) centralB) F)
    (m δ R : ℝ) (hm0 : 0 ≤ m) (hmb : m ≤ (1 + δ) / 2)
    (hδ0 : 0 ≤ δ) (hδmax : δ ≤ (1 : ℝ) / 6)
    (hFc : 0 ≤ F centralC) (hFb : 0 ≤ F centralB) (hw1 : F ((1 : ℝ) / 2) ≤ 1)
    (hP : ∀ x ∈ Icc (max 0 (m - δ)) m, F x = 1)
    (hR0 : 0 ≤ R)
    (hRleft : m < centralC →
      min m δ + (2 * centralB - 1 / 2) * (centralC - m) / (centralB - m) ≤ R)
    (hRinside : centralC ≤ m → max 0 (centralC - max 0 (m - δ)) ≤ R) :
    centralMass / 4 * (1 + F ((1 : ℝ) / 2)) + 3 / 5 * δ ≤
      (∫ x in centralC..centralB, F x * centralDensity x) + R := by
  have hcb := centralC_lt_half.le.trans half_lt_centralB.le
  have hcontJ := hcont.mono (Icc_subset_Icc centralC_pos.le le_rfl)
  have hconcJ := hconc.subset (Icc_subset_Icc centralC_pos.le le_rfl) (convex_Icc centralC centralB)
  have hmb' : m < centralB := by linarith [centralB_bracket.1, show (433 : ℝ) / 500 < centralB from centralB_bracket.1]
  have hFm : F m = 1 := hP m ⟨max_le hm0 (by linarith), le_rfl⟩
  have hδc : 3 / 5 * δ ≤ centralC := by
    have hc := centralC_bracket.1
    norm_num [cLower, bUpper] at hc
    linarith
  have hwM := mul_le_mul_of_nonneg_left hw1 (show 0 ≤ centralMass / 4 by linarith [centralMass_pos])
  by_cases hmc : m < centralC
  · have hh := left_peak_surplus_bound F hcont hconc m δ R hm0 hmc hFm hFb (hRleft hmc)
    have hmin : 3 / 5 * δ ≤ min centralC δ := le_min hδc (by linarith)
    nlinarith
  have hcm : centralC ≤ m := le_of_not_gt hmc
  by_cases hmδ : m < δ
  · have hR : centralC ≤ R := by
      have hh := hRinside hcm
      simpa only [max_eq_left (show m - δ ≤ 0 by linarith), sub_zero,
        max_eq_right centralC_pos.le] using hh
    have hh := plateau_weighted_lower F m m hcm le_rfl hmb'.le
      hcontJ hconcJ hFc hFb hFm hFm
    simp only [sub_self, mul_zero, add_zero] at hh
    nlinarith
  have hδm : δ ≤ m := le_of_not_gt hmδ
  by_cases hmh : m ≤ (1 : ℝ) / 2
  · let l := max centralC (m - δ)
    have hcl : centralC ≤ l := le_max_left _ _
    have hlm : l ≤ m := max_le hcm (by linarith)
    have hPl : ∀ x ∈ Icc l m, F x = 1 := by
      intro x hx
      exact hP x ⟨max_le (centralC_pos.le.trans (hcl.trans hx.1))
        ((le_max_right _ _).trans hx.1), hx.2⟩
    apply mixed_profile_of_endpoint_tests F l m R δ hcontJ hconcJ hcl hlm hmh hFc hFb hPl hw1
    · by_cases hmcδ : centralC + δ ≤ m
      · have hl : l = m - δ := max_eq_right (by linarith)
        rw [hl]
        have hh := interior_plateau_test m δ hδ0 hδmax hmcδ hmh
        unfold plateauIntegral at hh
        linarith
      · have hl : l = centralC := max_eq_left (by linarith)
        have hR : centralC - m + δ ≤ R := by
          have hh := hRinside hcm
          rw [max_eq_right (sub_nonneg.mpr hδm), max_eq_right (by linarith)] at hh
          linarith
        rw [hl, lossNormalized_at_c, sub_zero]
        have hh := crossing_plateau_test m δ hδ0 hδmax hcm (by linarith)
        linarith
    · have hlh : l ≤ (1 : ℝ) / 2 - δ := by
        exact max_le (by linarith [centralC_lt_third]) (by linarith)
      have hh := high_middle_plateau_test l δ hδ0 hδmax hcl hlh
      linarith
  · have hmh' : (1 : ℝ) / 2 ≤ m := (lt_of_not_ge hmh).le
    have hcl : centralC ≤ m - δ := by linarith [centralC_lt_third]
    have hPl : ∀ x ∈ Icc (m - δ) m, F x = 1 := by
      intro x hx
      exact hP x ⟨max_le (centralC_pos.le.trans (hcl.trans hx.1)) hx.1, hx.2⟩
    have hw : F ((1 : ℝ) / 2) = 1 := hPl _ ⟨by linarith, hmh'⟩
    have hh := weighted_centralRoof_lower F (m - δ) m hcontJ hconcJ hcl (by linarith)
      hmb' hFc hFb hPl
    have ht := right_plateau_test m δ hδ0 hδmax hmh' hmb
    unfold plateauIntegral at ht
    rw [hw]
    linarith

/-- All plateau locations are covered; the hypotheses on `R` are the explicit
geometric surplus estimates, not the central estimate itself. -/
theorem mixed_central_from_profile (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Icc (0 : ℝ) centralB))
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) centralB) F)
    (m δ R h T I1 : ℝ) (hm0 : 0 ≤ m) (hmb : m ≤ (1 + δ) / 2)
    (hδ0 : 0 ≤ δ) (hδmax : δ ≤ (1 : ℝ) / 6) (hh : 0 ≤ h)
    (hFc : 0 ≤ F centralC) (hFb : 0 ≤ F centralB) (hw1 : F ((1 : ℝ) / 2) ≤ 1)
    (hT : T - 1 = h * F ((1 : ℝ) / 2))
    (hP : ∀ x ∈ Icc (max 0 (m - δ)) m, F x = 1)
    (hR0 : 0 ≤ R)
    (hRleft : m < centralC →
      min m δ + (2 * centralB - 1 / 2) * (centralC - m) / (centralB - m) ≤ R)
    (hRinside : centralC ≤ m → max 0 (centralC - max 0 (m - δ)) ≤ R)
    (hretained : h * ((∫ x in centralC..centralB, F x * centralDensity x) + R) ≤ I1) :
    (29 / 250 + 3 / 5 * δ) * h + 29 / 250 * (T - 1) ≤ I1 := by
  have hn := mixed_normalized_from_profile F hcont hconc m δ R hm0 hmb hδ0 hδmax
    hFc hFb hw1 hP hR0 hRleft hRinside
  have hconcJ := hconc.subset (Icc_subset_Icc centralC_pos.le le_rfl) (convex_Icc centralC centralB)
  have hs := concave_secant_lower F centralC centralB ((1 : ℝ) / 2) hconcJ
    (centralC_lt_half.trans half_lt_centralB) ⟨centralC_lt_half.le, half_lt_centralB.le⟩
  have hw0 : 0 ≤ F ((1 : ℝ) / 2) := by
    have hq : 0 ≤ ((centralB - 1 / 2) * F centralC + (1 / 2 - centralC) * F centralB) /
        (centralB - centralC) :=
      div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr half_lt_centralB.le) hFc)
        (mul_nonneg (sub_nonneg.mpr centralC_lt_half.le) hFb))
        (sub_nonneg.mpr (centralC_lt_half.le.trans half_lt_centralB.le))
    exact hq.trans hs
  have hβ : (29 : ℝ) / 250 ≤ centralMass / 4 := by linarith [density_coefficient_bounds.1]
  have hb := mul_le_mul_of_nonneg_right hβ (show 0 ≤ 1 + F (1 / 2) by linarith)
  have hn' : (29 : ℝ) / 250 * (1 + F (1 / 2)) + 3 / 5 * δ ≤
      (∫ x in centralC..centralB, F x * centralDensity x) + R := by linarith
  have hmul := (mul_le_mul_of_nonneg_left hn' hh).trans hretained
  rw [hT]
  nlinarith

end

end TranslationCover.Profile
