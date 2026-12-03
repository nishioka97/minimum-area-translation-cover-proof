import TranslationCover.ArcBoundary
import TranslationCover.ArcAnchor

/-! # Pairing the four circular integrals and the four anchors -/

noncomputable section
open Set MeasureTheory

namespace TranslationCover.Alignment

def anchorSum (φ d u v zp zm : ℝ) : ℝ :=
  (d - u / 2) * (zp + circleHeight (qPlus φ)) +
  (d - (d - u + rotationError φ) / 2) * (zp + circleHeight (qMinus φ)) +
  (d - (v + rotationError φ) / 2) * (circleHeight (qMinus φ) - zm) +
  (d - (d - v) / 2) * (circleHeight (qPlus φ) - zm)

theorem anchorSum_identity {φ d u v zp zm : ℝ}
    (hφ : φ ∈ Icc 0 WidthOne.angle) (huv : v - u = shiftGap φ) :
    anchorSum φ d u v zp zm =
      3 * d / 2 * (Real.sqrt 3 - (zm - zp)) -
      (3 * Real.sqrt 3 * (1 + d) - (zm - zp)) * rotationError φ / 2 +
      Real.sqrt 3 * rotationError φ ^ 2 := by
  have hv : v = u + shiftGap φ := by linarith
  unfold anchorSum
  rw [hv, circleHeight_qPlus hφ, circleHeight_qMinus hφ]
  unfold shiftGap rotationError
  rw [qPlus_formula]
  have ht := Real.sin_sq_add_cos_sq φ
  have hm : Real.sqrt 3 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) = Real.sqrt 3 := by rw [ht]; ring
  nlinarith only [hm]

theorem anchorSum_lower {φ d u v zp zm T : ℝ}
    (hφ : φ ∈ Icc 0 WidthOne.angle) (hd : 0 ≤ d)
    (hη : rotationError φ ≤ d) (huv : v - u = shiftGap φ) (hT : zm - zp ≤ T) :
    3 * d / 2 * (Real.sqrt 3 - T) -
      (3 * Real.sqrt 3 * (1 + d) - T) * rotationError φ / 2 +
      Real.sqrt 3 * rotationError φ ^ 2 ≤ anchorSum φ d u v zp zm := by
  rw [anchorSum_identity hφ huv]
  have hp := mul_nonneg (show 0 ≤ 3 * d - rotationError φ by linarith)
    (sub_nonneg.mpr hT)
  nlinarith only [hp]

theorem four_arc_rises_lower {φ d u v : ℝ}
    (hφ : φ ∈ Icc 0 WidthOne.angle) (hd : 0 < d) (hdmax : d ≤ 5 / 24)
    (hu : u ∈ Icc (0 : ℝ) d) (hv : v ∈ Icc (0 : ℝ) d)
    (huv : v - u = shiftGap φ) :
    ArcAnalytic.circleCorrection d + Real.sqrt 3 * (1 + d) * rotationError φ -
        Real.sqrt 3 * rotationError φ ^ 2 - rotationError φ ^ 2 / Real.sqrt 3 ≤
      arcIntegral (qPlus φ) (d - u) +
      arcIntegral (qMinus φ) (max 0 (u - rotationError φ)) +
      arcIntegral (qMinus φ) (max 0 (d - v - rotationError φ)) +
      arcIntegral (qPlus φ) v := by
  have hr0 := shiftGap_nonneg hφ
  have hrd : shiftGap φ ≤ d := by linarith [hu.1, hv.2]
  have hη := rotationError_bounds hφ hdmax hrd
  have hqp : d ≤ qPlus φ := by
    unfold shiftGap at hr0
    linarith
  have hqm : d ≤ qMinus φ := hη.2.2.2.le
  have hqml : 0 ≤ qMinus φ := hd.le.trans hqm
  have hqmh : qMinus φ ≤ 1 / 2 := by
    have hsum := qPlus_qMinus φ
    unfold shiftGap at hr0
    linarith [Real.cos_le_one φ]
  have hl₁ : d - u ∈ Icc (0 : ℝ) d := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hl₂ : max 0 (u - rotationError φ) ∈ Icc (0 : ℝ) d :=
    ⟨le_max_left _ _, max_le hd.le (by linarith [hu.2, hη.1])⟩
  have hl₃ : max 0 (d - v - rotationError φ) ∈ Icc (0 : ℝ) d :=
    ⟨le_max_left _ _, max_le hd.le (by linarith [hv.1, hη.1])⟩
  have hp := arcIntegral_midpoint hqp hl₁ hv
  rw [show (d - u + v) / 2 = (d + shiftGap φ) / 2 by linarith [huv]] at hp
  let lm := (d - shiftGap φ) / 2 - rotationError φ
  let av := (max 0 (u - rotationError φ) + max 0 (d - v - rotationError φ)) / 2
  have hav : av ∈ Icc (0 : ℝ) d := by
    dsimp [av]
    constructor <;> linarith [hl₂.1, hl₂.2, hl₃.1, hl₃.2]
  have hlm : max 0 lm ≤ av := by
    apply max_le
    · exact hav.1
    · dsimp [lm, av]
      linarith [le_max_right 0 (u - rotationError φ),
        le_max_right 0 (d - v - rotationError φ)]
  have hlmI : max 0 lm ∈ Icc (0 : ℝ) d :=
    ⟨le_max_left _ _, hlm.trans hav.2⟩
  have hmono := arcIntegral_monotone hqm (by linarith : qMinus φ ≤ 1) hlmI hav hlm
  have hmid := arcIntegral_midpoint hqm hl₂ hl₃
  have htrunc := arcIntegral_truncate_lower hη.1 hqml
    (show -rotationError φ ≤ lm by dsimp [lm]; linarith)
    (show qMinus φ - min lm 0 ≤ 1 / 2 from by
      by_cases hl : lm ≤ 0
      · rw [min_eq_left hl]
        have hsum := qPlus_qMinus φ
        dsimp [lm, shiftGap, rotationError]
        linarith
      · rw [min_eq_right (le_of_not_ge hl)]
        simpa using hqmh)
  have hcancel := paired_arc_cancellation hφ hd.le (by linarith : d ≤ 1)
  dsimp [lm, av] at hmono htrunc
  linarith

end TranslationCover.Alignment
