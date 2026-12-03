import TranslationCover.ArcIntegral

/-! # Circular boundary inequalities from the actual target placements -/

noncomputable section
open Set

namespace TranslationCover.Alignment

theorem arcsin_qPlus {φ : ℝ} (hφ : φ ∈ Icc 0 WidthOne.angle) :
    Real.arcsin (qPlus φ) = WidthOne.angle + φ := by
  apply Real.arcsin_sin <;> dsimp [WidthOne.angle] at * <;>
    linarith [hφ.1, hφ.2, Real.pi_pos]

theorem arcsin_qMinus {φ : ℝ} (hφ : φ ∈ Icc 0 WidthOne.angle) :
    Real.arcsin (qMinus φ) = WidthOne.angle - φ := by
  apply Real.arcsin_sin <;> dsimp [WidthOne.angle] at * <;>
    linarith [hφ.1, hφ.2, Real.pi_pos]

theorem circleHeight_qPlus {φ : ℝ} (hφ : φ ∈ Icc 0 WidthOne.angle) :
    circleHeight (qPlus φ) = Real.sqrt 3 / 2 * Real.cos φ - Real.sin φ / 2 := by
  have hc : WidthOne.angle + φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp [WidthOne.angle] at *
    constructor <;> linarith [hφ.1, hφ.2, Real.pi_pos]
  rw [qPlus, circleHeight_sin hc, Real.cos_add, WidthOne.cos_angle, WidthOne.sin_angle]
  ring

theorem circleHeight_qMinus {φ : ℝ} (hφ : φ ∈ Icc 0 WidthOne.angle) :
    circleHeight (qMinus φ) = Real.sqrt 3 / 2 * Real.cos φ + Real.sin φ / 2 := by
  have hc : WidthOne.angle - φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp [WidthOne.angle] at *
    constructor <;> linarith [hφ.1, hφ.2, Real.pi_pos]
  rw [qMinus, circleHeight_sin hc, Real.cos_sub, WidthOne.cos_angle, WidthOne.sin_angle]
  ring

theorem circleHeight_even (x : ℝ) : circleHeight (-x) = circleHeight x := by
  simp [circleHeight]

/-- The entire upper circular arc is supplied by one fixed target placement. -/
theorem point_on_arcTarget {φ s : ℝ} (hφ : φ ∈ Icc 0 WidthOne.angle)
    (hs : s ∈ Icc (-qPlus φ) (qMinus φ)) :
    ∃ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint φ θ = point s (circleHeight s) := by
  have hq := qPlus_qMinus_range hφ
  have hsin : -1 ≤ s ∧ s ≤ 1 := ⟨by linarith [hq.1.2, hs.1],
    hs.2.trans hq.2.2.le⟩
  have hlo := Real.arcsin_le_arcsin hs.1
  have hhi := Real.arcsin_le_arcsin hs.2
  rw [Real.arcsin_neg, arcsin_qPlus hφ] at hlo
  rw [arcsin_qMinus hφ] at hhi
  refine ⟨φ + Real.arcsin s, ⟨by linarith, by linarith⟩, ?_⟩
  unfold arcPoint
  rw [show φ + Real.arcsin s - φ = Real.arcsin s by ring,
    Real.sin_arcsin hsin.1 hsin.2, Real.cos_arcsin]
  rfl

theorem arc_section_bounds {f g : ℝ → ℝ} {L φ : ℝ} {p q : Plane}
    (hφ : φ ∈ Icc 0 WidthOne.angle)
    (harcs : ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint φ θ + p ∈ sectionBody f g L ∧
      -arcPoint φ θ + q ∈ sectionBody f g L)
    {s : ℝ} (hs : s ∈ Icc (-qPlus φ) (qMinus φ)) :
    circleHeight s + p 1 ≤ f (s + p 0) ∧
      circleHeight s - q 1 ≤ g (-s + q 0) := by
  obtain ⟨θ, hθ, he⟩ := point_on_arcTarget hφ hs
  have ha := harcs θ hθ
  rw [he] at ha
  have hf := ha.1.2.2.2
  have hg := ha.2.2.2.1
  change circleHeight s + p 1 ≤ f (s + p 0) at hf
  change -g (-s + q 0) ≤ -circleHeight s + q 1 at hg
  exact ⟨hf, by linarith⟩

theorem left_right_arc_bounds {f g : ℝ → ℝ} {L d φ : ℝ} {p q : Plane}
    (hφ : φ ∈ Icc 0 WidthOne.angle) (hdq : d ≤ qMinus φ)
    (harcs : ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint φ θ + p ∈ sectionBody f g L ∧
      -arcPoint φ θ + q ∈ sectionBody f g L)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) d) :
    circleHeight (qPlus φ - x) + p 1 ≤ f (p 0 - qPlus φ + x) ∧
    circleHeight (qMinus φ - x) + p 1 ≤ f (p 0 + qMinus φ - x) ∧
    circleHeight (qMinus φ - x) - q 1 ≤ g (q 0 - qMinus φ + x) ∧
    circleHeight (qPlus φ - x) - q 1 ≤ g (q 0 + qPlus φ - x) := by
  have hp : 0 ≤ qPlus φ := by
    have := shiftGap_nonneg hφ
    unfold shiftGap at this
    linarith
  have h₁ := arc_section_bounds hφ harcs (s := -(qPlus φ - x))
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h₂ := arc_section_bounds hφ harcs (s := qMinus φ - x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [circleHeight_even] at h₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert h₁.1 using 1 <;> congr 1 <;> ring
  · convert h₂.1 using 1 <;> congr 1 <;> ring
  · convert h₂.2 using 1 <;> congr 1 <;> ring
  · convert h₁.2 using 1 <;> congr 1 <;> ring

end TranslationCover.Alignment
