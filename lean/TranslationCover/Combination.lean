import TranslationCover.Certificate

/-!
# The scalar combination from Section 7 of the manuscript

This file proves the algebraic implication from the central estimate, the two
end estimates, and the disk minorant to strict positivity of the area excess.
The estimates are explicit hypotheses. This file does not assert that they
hold for a geometric translation cover; that analytic and geometric step is
separate from this algebraic theorem.
-/

namespace TranslationCover.Combination

noncomputable def heightCoefficient (d : ℝ) : ℝ :=
  29 / 250 + 3 / 5 * min d (1 / 6) - d

noncomputable def diskMinorant (d : ℝ) : ℝ :=
  164 / 87 * d * Real.sqrt d + 28 / 45 * d ^ 2 * Real.sqrt d

noncomputable def phi (d J : ℝ) : ℝ :=
  5307 / 62500 - 196 / 225 * d + 3 / 5 * d * min d (1 / 6) - d ^ 2 +
    (1 - 29 / (375 * d)) * J

theorem heightCoefficient_lower_bound (d : ℝ) (hd : d ≤ 5 / 24) :
    23 / 3000 ≤ heightCoefficient d := by
  unfold heightCoefficient
  by_cases h : d ≤ 1 / 6
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right (le_of_not_ge h)]
    linarith

theorem weight_nonneg (d : ℝ) (hd : 0 < d) :
    0 ≤ (29 : ℝ) / (375 * d) := by positivity

theorem weight_le_one (d : ℝ) (hd : 29 / 375 ≤ d) :
    (29 : ℝ) / (375 * d) ≤ 1 := by
  have hdpos : 0 < 375 * d := by linarith
  apply (div_le_one hdpos).2
  linarith

theorem phi_mono (d J₁ J₂ : ℝ) (hd : 29 / 375 ≤ d) (hJ : J₁ ≤ J₂) :
    phi d J₁ ≤ phi d J₂ := by
  have hw : 0 ≤ 1 - (29 : ℝ) / (375 * d) := sub_nonneg.mpr (weight_le_one d hd)
  unfold phi
  exact add_le_add_left (mul_le_mul_of_nonneg_left hJ hw) _

theorem phi_diskMinorant_positive (d : ℝ) (hd : 29 / 375 ≤ d) :
    0 < phi d (diskMinorant d) := by
  have hdpos : 0 < d := by linarith
  let x := Real.sqrt d
  have hxpos : 0 < x := Real.sqrt_pos.2 hdpos
  have hx0 : 0 ≤ x := le_of_lt hxpos
  have hx2 : x ^ 2 = d := Real.sq_sqrt (le_of_lt hdpos)
  have hminor : diskMinorant d = 164 / 87 * d * x + 28 / 45 * d ^ 2 * x := rfl
  by_cases hsmall : d ≤ 1 / 6
  · have hxquarter : (1 : ℝ) / 4 ≤ x := by nlinarith
    have hQ := Certificate.Q0_lower_bound x hxquarter
    have heq : phi d (diskMinorant d) = Certificate.Q0 x := by
      unfold phi Certificate.Q0
      rw [min_eq_left hsmall, hminor, ← hx2]
      field_simp
      <;> ring
    rw [heq]
    linarith
  · have hxlarge : (2 : ℝ) / 5 ≤ x := by nlinarith
    have hQ := Certificate.Q1_lower_bound x hxlarge
    have heq : phi d (diskMinorant d) = Certificate.Q1 x := by
      unfold phi Certificate.Q1 Certificate.Q0
      rw [min_eq_right (le_of_not_ge hsmall), hminor, ← hx2]
      field_simp
      <;> ring
    rw [heq]
    linarith

theorem phi_positive (d J : ℝ) (hd : 29 / 375 ≤ d)
    (hJ : diskMinorant d ≤ J) : 0 < phi d J :=
  lt_of_lt_of_le (phi_diskMinorant_positive d hd) (phi_mono d _ _ hd hJ)

theorem small_parameter_positive_of_estimates
    (d h T I₁ I₂ : ℝ) (hd : 0 < d) (hdmax : d ≤ 29 / 375)
    (hh : 0 ≤ h) (hT : 1 ≤ T)
    (hcentral : (29 / 250 + 3 / 5 * min d (1 / 6)) * h +
      29 / 250 * (T - 1) ≤ I₁)
    (harc : 3 * d / 2 * (433 / 250 - T) + d ^ 2 / 6 ≤ I₂) :
    0 < I₁ + I₂ - d * (1 + h) := by
  have hc := heightCoefficient_lower_bound d (by linarith)
  have hcpos : 0 ≤ heightCoefficient d := by linarith
  have hterm₁ := mul_nonneg hcpos hh
  have hb : 0 ≤ (29 : ℝ) / 250 - 3 * d / 2 := by linarith
  have hterm₂ := mul_nonneg hb (sub_nonneg.mpr hT)
  have hpositive : 0 < (49 : ℝ) / 500 * d + d ^ 2 / 6 := by positivity
  unfold heightCoefficient at hterm₁
  nlinarith

theorem large_parameter_lower_bound_of_estimates
    (d h T I₁ I₂ J : ℝ) (hd : 29 / 375 ≤ d) (hdmax : d ≤ 5 / 24)
    (hh : d ≤ h)
    (hcentral : (29 / 250 + 3 / 5 * min d (1 / 6)) * h +
      29 / 250 * (T - 1) ≤ I₁)
    (harc : 3 * d / 2 * (433 / 250 - T) + d ^ 2 / 6 ≤ I₂)
    (hdisk : J ≤ I₂) :
    phi d J ≤ I₁ + I₂ - d * (1 + h) := by
  have hdpos : 0 < d := by linarith
  have hdne : d ≠ 0 := ne_of_gt hdpos
  let w : ℝ := 29 / (375 * d)
  have hw0 : 0 ≤ w := weight_nonneg d hdpos
  have hw1 : w ≤ 1 := weight_le_one d hd
  have hmixture : w * (3 * d / 2 * (433 / 250 - T) + d ^ 2 / 6) +
      (1 - w) * J ≤ I₂ := by
    have h₁ := mul_le_mul_of_nonneg_left harc hw0
    have h₂ := mul_le_mul_of_nonneg_left hdisk (sub_nonneg.mpr hw1)
    nlinarith
  have hsum : (29 / 250 + 3 / 5 * min d (1 / 6)) * h +
      29 / 250 * (T - 1) +
      w * (3 * d / 2 * (433 / 250 - T) + d ^ 2 / 6) + (1 - w) * J -
      d * (1 + h) ≤ I₁ + I₂ - d * (1 + h) := by linarith
  have hid : (29 / 250 + 3 / 5 * min d (1 / 6)) * h +
      29 / 250 * (T - 1) +
      w * (3 * d / 2 * (433 / 250 - T) + d ^ 2 / 6) + (1 - w) * J -
      d * (1 + h) =
      phi d J + heightCoefficient d * (h - d) := by
    unfold phi heightCoefficient w
    field_simp
    <;> ring
  rw [hid] at hsum
  have hc := heightCoefficient_lower_bound d hdmax
  have hc0 : 0 ≤ heightCoefficient d := by linarith
  have hextra := mul_nonneg hc0 (sub_nonneg.mpr hh)
  linarith

/-- Section 7 as a conditional scalar theorem. The hypotheses are exactly the
numerical estimates that must still be supplied by the geometric analysis. -/
theorem scalar_positive_of_estimates
    (d h T I₁ I₂ J : ℝ) (hd : 0 < d) (hdmax : d ≤ 5 / 24)
    (hh : d ≤ h) (hT : 1 ≤ T)
    (hcentral : (29 / 250 + 3 / 5 * min d (1 / 6)) * h +
      29 / 250 * (T - 1) ≤ I₁)
    (harc : 3 * d / 2 * (433 / 250 - T) + d ^ 2 / 6 ≤ I₂)
    (hdisk : J ≤ I₂)
    (hminorant : diskMinorant d ≤ J) :
    0 < I₁ + I₂ - d * (1 + h) := by
  by_cases hsmall : d ≤ 29 / 375
  · exact small_parameter_positive_of_estimates d h T I₁ I₂ hd hsmall
      (le_trans (le_of_lt hd) hh) hT hcentral harc
  · have hlarge : 29 / 375 ≤ d := le_of_not_ge hsmall
    exact lt_of_lt_of_le (phi_positive d J hlarge hminorant)
      (large_parameter_lower_bound_of_estimates d h T I₁ I₂ J hlarge hdmax
        hh hcentral harc hdisk)

#print axioms scalar_positive_of_estimates

end TranslationCover.Combination
