import TranslationCover.AlignedPlacements
import TranslationCover.ArcAnalytic
import TranslationCover.Sections
import TranslationCover.Sliding

/-! # Quantitative bounds for the angle of an aligned pair -/

noncomputable section
open Set Metric

namespace TranslationCover.Alignment

def qPlus (φ : ℝ) : ℝ := Real.sin (WidthOne.angle + φ)
def qMinus (φ : ℝ) : ℝ := Real.sin (WidthOne.angle - φ)
def shiftGap (φ : ℝ) : ℝ := 2 * qPlus φ - 1
def rotationError (φ : ℝ) : ℝ := 1 - Real.cos φ

theorem qPlus_formula (φ : ℝ) :
    qPlus φ = Real.cos φ / 2 + Real.sqrt 3 / 2 * Real.sin φ := by
  simp [qPlus, Real.sin_add]
  ring

theorem qMinus_formula (φ : ℝ) :
    qMinus φ = Real.cos φ / 2 - Real.sqrt 3 / 2 * Real.sin φ := by
  simp [qMinus, Real.sin_sub]
  ring

theorem qPlus_qMinus (φ : ℝ) : qPlus φ + qMinus φ = Real.cos φ := by
  rw [qPlus_formula, qMinus_formula]
  ring

theorem gap_error_relation (φ : ℝ) :
    shiftGap φ + rotationError φ = Real.sqrt 3 * Real.sin φ := by
  unfold shiftGap rotationError
  rw [qPlus_formula]
  ring

theorem rotation_error_identity (φ : ℝ) :
    (shiftGap φ) ^ 2 = rotationError φ *
      (6 - 2 * shiftGap φ - 4 * rotationError φ) := by
  have h := congrArg (fun x : ℝ => x ^ 2) (gap_error_relation φ)
  dsimp only at h
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
  have hc : Real.cos φ = 1 - rotationError φ := by unfold rotationError; ring
  have ht := Real.sin_sq_add_cos_sq φ
  rw [hc] at ht
  nlinarith only [h, ht]

theorem shiftGap_nonneg {φ : ℝ} (hφ : φ ∈ Icc 0 WidthOne.angle) :
    0 ≤ shiftGap φ := by
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by dsimp [WidthOne.angle]; linarith [Real.pi_pos] : -(Real.pi / 2) ≤ WidthOne.angle)
    (by dsimp [WidthOne.angle] at *; linarith [hφ.2, Real.pi_pos] :
      WidthOne.angle + φ ≤ Real.pi / 2)
    (by linarith [hφ.1] : WidthOne.angle ≤ WidthOne.angle + φ)
  rw [WidthOne.sin_angle] at h
  unfold shiftGap qPlus
  linarith

theorem rotationError_initial {φ : ℝ} (hφ : φ ∈ Icc 0 WidthOne.angle) :
    0 ≤ rotationError φ ∧ rotationError φ ≤ 1 - Real.sqrt 3 / 2 := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi hφ.1
    (by dsimp [WidthOne.angle]; linarith [Real.pi_pos] : WidthOne.angle ≤ Real.pi) hφ.2
  rw [WidthOne.cos_angle] at h
  unfold rotationError
  constructor
  · linarith [Real.cos_le_one φ]
  · linarith

/-- The quadratic error bound follows from the angle identity in two steps. -/
theorem rotationError_bounds {φ d : ℝ} (hφ : φ ∈ Icc 0 WidthOne.angle)
    (hd : d ≤ 5 / 24) (hrd : shiftGap φ ≤ d) :
    0 ≤ rotationError φ ∧ rotationError φ ≤ 2 * d ^ 2 / 11 ∧
      rotationError φ ≤ d ∧ d < qMinus φ := by
  let r := shiftGap φ
  let η := rotationError φ
  have hr0 : 0 ≤ r := shiftGap_nonneg hφ
  have hd0 : 0 ≤ d := hr0.trans hrd
  have hη := rotationError_initial hφ
  have hrel : r ^ 2 = η * (6 - 2 * r - 4 * η) := rotation_error_identity φ
  have hs := Certificate.sqrt_three_bracket.1
  have hfac : 5 ≤ 6 - 2 * r - 4 * η := by
    dsimp [r, η] at *
    linarith [hη.2]
  have hfirst : η ≤ r ^ 2 / 5 := by
    have hmul := mul_le_mul_of_nonneg_left hfac hη.1
    nlinarith only [hrel, hmul]
  have hrsq : r ^ 2 ≤ d ^ 2 := by nlinarith
  have hdsq : d ^ 2 ≤ (5 / 24 : ℝ) ^ 2 := by nlinarith
  have hηsmall : η ≤ 5 / 576 := by linarith
  have hfac2 : 11 / 2 ≤ 6 - 2 * r - 4 * η := by
    dsimp [r] at *
    linarith
  have hsecond : η ≤ 2 * d ^ 2 / 11 := by
    have hmul := mul_le_mul_of_nonneg_left hfac2 hη.1
    nlinarith only [hrel, hmul, hrsq]
  have hηd : η ≤ d := by
    have hsmall := mul_le_mul_of_nonneg_left hd hd0
    nlinarith only [hsecond, hsmall, hd0]
  refine ⟨hη.1, hsecond, hηd, ?_⟩
  have hqm : qMinus φ = (1 - r) / 2 - η := by
    have := qPlus_qMinus φ
    dsimp [r, shiftGap, η, rotationError]
    linarith
  rw [hqm]
  dsimp [r] at *
  linarith

theorem aligned_gap_le {f g : ℝ → ℝ} {d φ : ℝ} {p q : Plane}
    (halign : p 0 = q 0)
    (harcs : ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint φ θ + p ∈ sectionBody f g (1 + d) ∧
      -arcPoint φ θ + q ∈ sectionBody f g (1 + d)) :
    shiftGap φ ≤ d := by
  have ha := WidthOne.angle_nonneg
  have hleft := (harcs (-WidthOne.angle) ⟨le_rfl, by linarith⟩).1.1
  have hright := (harcs (-WidthOne.angle) ⟨le_rfl, by linarith⟩).2.2.1
  change 0 ≤ Real.sin (-WidthOne.angle - φ) + p 0 at hleft
  change -Real.sin (-WidthOne.angle - φ) + q 0 ≤ 1 + d at hright
  have hs : Real.sin (-WidthOne.angle - φ) = -qPlus φ := by
    rw [show -WidthOne.angle - φ = -(WidthOne.angle + φ) by ring, Real.sin_neg]
    rfl
  rw [hs] at hleft hright
  unfold shiftGap
  linarith

theorem aligned_shifts {f g : ℝ → ℝ} {d φ : ℝ} {p q : Plane}
    (hφ : φ ∈ Icc 0 WidthOne.angle) (halign : p 0 = q 0)
    (harcs : ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint φ θ + p ∈ sectionBody f g (1 + d) ∧
      -arcPoint φ θ + q ∈ sectionBody f g (1 + d)) :
    let u := p 0 - qPlus φ
    let v := p 0 + qPlus φ - 1
    u ∈ Icc (0 : ℝ) d ∧ v ∈ Icc (0 : ℝ) d ∧
    v - u = shiftGap φ ∧ p 0 = 1 / 2 + (u + v) / 2 := by
  dsimp
  have ha := WidthOne.angle_nonneg
  have hleft := (harcs (-WidthOne.angle) ⟨le_rfl, by linarith⟩).1.1
  have hright := (harcs (-WidthOne.angle) ⟨le_rfl, by linarith⟩).2.2.1
  change 0 ≤ Real.sin (-WidthOne.angle - φ) + p 0 at hleft
  change -Real.sin (-WidthOne.angle - φ) + q 0 ≤ 1 + d at hright
  have hs : Real.sin (-WidthOne.angle - φ) = -qPlus φ := by
    rw [show -WidthOne.angle - φ = -(WidthOne.angle + φ) by ring, Real.sin_neg]
    rfl
  rw [hs] at hleft hright
  have hr := shiftGap_nonneg hφ
  unfold shiftGap at *
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by ring, by ring⟩

end TranslationCover.Alignment
