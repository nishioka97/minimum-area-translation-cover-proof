import TranslationCover.LossComparisons

/-! # Reduction of all interior plateau positions to the two certified tests -/

namespace TranslationCover.LossShape

open TranslationCover.Certificate TranslationCover.Profile Set MeasureTheory

noncomputable section

theorem centralMass_pos : 0 < centralMass := by
  have hb := centralB_bracket.1
  norm_num [bLower, centralMass] at *
  linarith

theorem centralC_lt_third : centralC < (1 : ℝ) / 3 := by
  have hc := centralC_bracket.2
  norm_num [cUpper, bLower] at hc
  linarith

theorem peakMiddle_monotone : MonotoneOn peakMiddle (Icc centralC ((1 : ℝ) / 2)) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_left (by linarith [half_lt_centralB])
    (by linarith [hy.2, half_lt_centralB]) (by linarith)

theorem peakMiddle_le_one (m : ℝ) (hm : m ≤ (1 : ℝ) / 2) : peakMiddle m ≤ 1 := by
  unfold peakMiddle
  apply (div_le_one (by linarith [half_lt_centralB])).mpr
  linarith

@[simp] theorem peakMiddle_half : peakMiddle ((1 : ℝ) / 2) = 1 := by
  unfold peakMiddle
  exact div_self (by linarith [half_lt_centralB])

@[simp] theorem lossNormalized_at_c : lossNormalized centralC = 0 := by simp [lossNormalized]

theorem lossNormalized_nonneg (v : ℝ) (hvc : centralC ≤ v) (hvb : v ≤ centralB) :
    0 ≤ lossNormalized v := by
  have h := lossNormalized_monotone
    ⟨le_rfl, centralC_lt_half.le.trans half_lt_centralB.le⟩ ⟨hvc, hvb⟩ hvc
  simpa only [lossNormalized_at_c] using h

theorem middle_plateau_test (δ : ℝ) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 6) :
    centralMass / 2 + 3 / 5 * δ < plateauIntegral ((1 : ℝ) / 2) δ := by
  have hD := lossNormalized_lipschitz ((1 : ℝ) / 3) (1 / 2 - δ)
    centralC_lt_third.le (by linarith) (by linarith [half_lt_centralB])
  have ht := first_chord_test
  rw [← lossNormalized_eq_chordLoss ((1 : ℝ) / 3) centralC_lt_third.le
      (by linarith [half_lt_centralB]),
    ← lossNormalized_eq_chordLoss ((1 : ℝ) / 2) centralC_lt_half.le half_lt_centralB.le] at ht
  unfold plateauIntegral
  norm_num only at *
  linarith

theorem left_plateau_test (δ : ℝ) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 6) :
    centralMass / 4 * (1 + peakMiddle (centralC + δ)) + 3 / 5 * δ <
      centralMass - lossNormalized (centralB - δ) := by
  have hcb : centralC + (1 : ℝ) / 6 < (1 : ℝ) / 2 := by linarith [centralC_lt_third]
  have hD := lossNormalized_lipschitz (centralB - 1 / 6) (centralB - δ)
    (by unfold centralC at *; linarith [half_lt_centralB, centralC_lt_third])
    (by linarith) (by linarith)
  have hw := peakMiddle_monotone ⟨by linarith, by linarith⟩
    ⟨by linarith, hcb.le⟩ (show centralC + δ ≤ centralC + 1 / 6 by linarith)
  have ht := second_chord_test
  rw [← lossNormalized_eq_chordLoss (centralB - 1 / 6)
    (by unfold centralC at *; linarith [half_lt_centralB, centralC_lt_third]) (by linarith)] at ht
  have hw0 : peakMiddle (centralC + 1 / 6) =
      (centralB - 1 / 2) / (centralB - centralC - 1 / 6) := by
    unfold peakMiddle
    congr 1
    ring
  rw [← hw0] at ht
  nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ centralMass / 4 by linarith [centralMass_pos])]

def plateauGap (m δ : ℝ) : ℝ :=
  plateauIntegral m δ - centralMass / 4 * (1 + peakMiddle m) - 3 / 5 * δ

theorem plateauGap_concave (δ : ℝ) (hδ : 0 ≤ δ) :
    ConcaveOn ℝ (Icc (centralC + δ) ((1 : ℝ) / 2)) (fun m => plateauGap m δ) := by
  have hw := peakMiddle_convex.subset
    (Icc_subset_Icc (show centralC ≤ centralC + δ by linarith) le_rfl) (convex_Icc _ _)
  have hw1 : ConvexOn ℝ (Icc (centralC + δ) ((1 : ℝ) / 2))
      (fun m => centralMass / 4 * (1 + peakMiddle m)) := by
    simpa only [Pi.add_apply, smul_eq_mul] using
      (ConvexOn.smul (show 0 ≤ centralMass / 4 by linarith [centralMass_pos])
        ((convexOn_const (1 : ℝ) (convex_Icc _ _)).add hw))
  exact ((plateauIntegral_concave δ hδ).sub hw1).sub
    (convexOn_const (3 / 5 * δ) (convex_Icc _ _))

theorem interior_plateau_test (m δ : ℝ) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 6)
    (hmc : centralC + δ ≤ m) (hmh : m ≤ (1 : ℝ) / 2) :
    centralMass / 4 * (1 + peakMiddle m) + 3 / 5 * δ ≤ plateauIntegral m δ := by
  have hcb : centralC + δ < (1 : ℝ) / 2 := by linarith [centralC_lt_third]
  have hleft : 0 < plateauGap (centralC + δ) δ := by
    have hh := left_plateau_test δ hδ hδmax
    have he1 : centralC + δ - δ = centralC := by ring
    have he2 : 1 - (centralC + δ) = centralB - δ := by unfold centralC; ring
    simp only [plateauGap, plateauIntegral, he1, he2, lossNormalized_at_c, sub_zero]
    linarith
  have hright : 0 < plateauGap ((1 : ℝ) / 2) δ := by
    have hh := middle_plateau_test δ hδ hδmax
    simp only [plateauGap, peakMiddle_half]
    linarith
  have hh := concave_secant_lower (fun x => plateauGap x δ)
    (centralC + δ) ((1 : ℝ) / 2) m (plateauGap_concave δ hδ) hcb ⟨hmc, hmh⟩
  have hnum : 0 ≤ (1 / 2 - m) * plateauGap (centralC + δ) δ +
      (m - (centralC + δ)) * plateauGap (1 / 2) δ :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hmh) hleft.le)
      (mul_nonneg (sub_nonneg.mpr hmc) hright.le)
  have hquot := div_nonneg hnum (sub_nonneg.mpr hcb.le)
  have hg : 0 ≤ plateauGap m δ := hquot.trans hh
  unfold plateauGap at hg
  linarith

theorem crossing_plateau_test (m δ : ℝ) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 6)
    (hmc : centralC ≤ m) (hmδ : m ≤ centralC + δ) :
    centralMass / 4 * (1 + peakMiddle m) + 3 / 5 * δ ≤
      centralMass - lossNormalized (1 - m) + (centralC - m + δ) := by
  have hcb : centralC + δ < (1 : ℝ) / 2 := by linarith [centralC_lt_third]
  have ht := (left_plateau_test δ hδ hδmax).le
  have hD := lossNormalized_lipschitz (centralB - δ) (1 - m)
    (by unfold centralC at *; linarith [half_lt_centralB, centralC_lt_third])
    (by unfold centralC at hmδ; linarith) (by unfold centralC at hmc; linarith)
  have hw := peakMiddle_monotone ⟨hmc, hmδ.trans hcb.le⟩
    ⟨by linarith, hcb.le⟩ hmδ
  have hwM := mul_le_mul_of_nonneg_left hw (show 0 ≤ centralMass / 4 by linarith [centralMass_pos])
  unfold centralC at *
  nlinarith

theorem high_middle_plateau_test (l δ : ℝ) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 6)
    (hlc : centralC ≤ l) (hl : l ≤ (1 : ℝ) / 2 - δ) :
    centralMass / 2 + 3 / 5 * δ ≤
      centralMass - lossNormalized l - lossNormalized ((1 : ℝ) / 2) := by
  have ht := middle_plateau_test δ hδ hδmax
  have hm := lossNormalized_monotone ⟨hlc, by linarith [half_lt_centralB]⟩
    ⟨hlc.trans hl, by linarith [half_lt_centralB]⟩ hl
  unfold plateauIntegral at ht
  norm_num only at ht
  linarith

theorem plateauIntegral_right_monotone (δ : ℝ) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 6) :
    MonotoneOn (fun m => plateauIntegral m δ) (Icc ((1 : ℝ) / 2) ((1 + δ) / 2)) := by
  have hd (x : ℝ) (hx : x ∈ Icc ((1 : ℝ) / 2) ((1 + δ) / 2)) :=
    plateauIntegral_hasDerivAt x δ (by linarith [hx.1, centralC_lt_third])
      (by linarith [hx.2, centralC_lt_third])
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (by intro x hx; exact (hd x hx).continuousAt.continuousWithinAt)
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv]
    have hh := lossSlope_mono_half
      (show x - δ ∈ Icc centralC ((1 : ℝ) / 2) from ⟨by linarith [hx.1, centralC_lt_third], by linarith [hx.2]⟩)
      (show 1 - x ∈ Icc centralC ((1 : ℝ) / 2) from ⟨by linarith [hx.2, centralC_lt_third], by linarith [hx.1]⟩)
      (show x - δ ≤ 1 - x by linarith [hx.2])
    linarith

theorem right_plateau_test (m δ : ℝ) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 6)
    (hmh : (1 : ℝ) / 2 ≤ m) (hmb : m ≤ (1 + δ) / 2) :
    centralMass / 2 + 3 / 5 * δ ≤ plateauIntegral m δ := by
  have hm := plateauIntegral_right_monotone δ hδ hδmax
    ⟨le_rfl, by linarith⟩ ⟨hmh, hmb⟩ hmh
  exact (middle_plateau_test δ hδ hδmax).le.trans hm

end

end TranslationCover.LossShape
