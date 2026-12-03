import TranslationCover.Combination

/-!
# An analytic lower bound for the disk integral

The integral in this file is a genuine Lebesgue interval integral, not a
symbolic stand-in for a geometric estimate.  The link from the end correction
of a translation cover to this integral remains a separate geometric lemma.
-/

namespace TranslationCover.DiskIntegral

open MeasureTheory

noncomputable def diskIntegral (d : ℝ) : ℝ :=
  2 * d * ∫ u in (0 : ℝ)..1,
    Real.sqrt u * Real.sqrt (2 * d + (2 - u) * d ^ 2)

noncomputable def normalizedDiskIntegral (d : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1,
    Real.sqrt u * Real.sqrt (2 * d + (2 - u) * d ^ 2)

theorem diskIntegral_eq_mul_normalized (d : ℝ) :
    diskIntegral d = d * normalizedDiskIntegral d := by
  unfold diskIntegral normalizedDiskIntegral
  ring

/-- The normalized integral is exactly the original circular-end integral. -/
theorem diskIntegral_eq_end_integral (d : ℝ) :
    diskIntegral d = 2 * ∫ y in (0 : ℝ)..d,
      Real.sqrt (y * (2 * (1 + d) - y)) := by
  have hscale : d * (∫ u in (0 : ℝ)..1,
      Real.sqrt ((d * u) * (2 * (1 + d) - d * u))) =
      ∫ y in (0 : ℝ)..d, Real.sqrt (y * (2 * (1 + d) - y)) := by
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left
        (fun y : ℝ => Real.sqrt (y * (2 * (1 + d) - y))) (a := 0) (b := 1) d)
  have hcongr : (∫ u in (0 : ℝ)..1,
      Real.sqrt ((d * u) * (2 * (1 + d) - d * u))) =
      ∫ u in (0 : ℝ)..1, Real.sqrt u * Real.sqrt (2 * d + (2 - u) * d ^ 2) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu0 : 0 ≤ u := by simpa using hu.1
    change Real.sqrt ((d * u) * (2 * (1 + d) - d * u)) =
      Real.sqrt u * Real.sqrt (2 * d + (2 - u) * d ^ 2)
    rw [show (d * u) * (2 * (1 + d) - d * u) =
      u * (2 * d + (2 - u) * d ^ 2) by ring, Real.sqrt_mul hu0]
  rw [hcongr] at hscale
  unfold diskIntegral
  linarith

theorem sqrt_linear_minorant (y : ℝ) (hy : 0 ≤ y) (hmax : y ≤ 5 / 12) :
    Real.sqrt 2 + y / 3 ≤ Real.sqrt (2 + y) := by
  have hs := Certificate.sqrt_two_bracket.2
  have hsq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hs) hy
  have hy2 : y ^ 2 ≤ (5 / 12 : ℝ) * y := by nlinarith
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem integral_sqrt : (∫ u in (0 : ℝ)..1, Real.sqrt u) = 2 / 3 := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
  norm_num

theorem integral_mul_sqrt : (∫ u in (0 : ℝ)..1, u * Real.sqrt u) = 2 / 5 := by
  have heq : (∫ u in (0 : ℝ)..1, u * Real.sqrt u) =
      ∫ u in (0 : ℝ)..1, u ^ (3 / 2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu0 : 0 ≤ u := by simpa using hu.1
    change u * Real.sqrt u = u ^ (3 / 2 : ℝ)
    rw [Real.sqrt_eq_rpow]
    have h := Real.rpow_add_of_nonneg hu0 (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    norm_num at h
    exact h.symm
  rw [heq, integral_rpow
    (Or.inl (by norm_num : (-1 : ℝ) < 3 / 2))]
  norm_num

theorem integral_linear_minorant (d : ℝ) :
    (∫ u in (0 : ℝ)..1,
      Real.sqrt u * (Real.sqrt 2 + (2 - u) * d / 3)) =
    2 * Real.sqrt 2 / 3 + 14 * d / 45 := by
  have h₁ : IntervalIntegrable (fun u : ℝ => Real.sqrt u) volume 0 1 :=
    Real.continuous_sqrt.intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun u : ℝ => u * Real.sqrt u) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => u * Real.sqrt u)).intervalIntegrable 0 1
  have heq : (fun u : ℝ => Real.sqrt u * (Real.sqrt 2 + (2 - u) * d / 3)) =
      fun u : ℝ => Real.sqrt 2 * Real.sqrt u +
        (d / 3) * (2 * Real.sqrt u - u * Real.sqrt u) := by
    funext u
    ring
  rw [heq, intervalIntegral.integral_add (h₁.const_mul _) ((h₁.const_mul 2).sub h₂ |>.const_mul _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (h₁.const_mul 2) h₂,
    intervalIntegral.integral_const_mul, integral_sqrt, integral_mul_sqrt]
  ring

theorem normalized_integral_lower_bound (d : ℝ) (hd : 0 ≤ d) (hmax : d ≤ 5 / 24) :
    82 / 87 + 14 * d / 45 ≤
      ∫ u in (0 : ℝ)..1, Real.sqrt u * Real.sqrt (2 + (2 - u) * d) := by
  have h₁ : IntervalIntegrable
      (fun u : ℝ => Real.sqrt u * (Real.sqrt 2 + (2 - u) * d / 3)) volume 0 1 :=
    (by fun_prop : Continuous
      (fun u : ℝ => Real.sqrt u * (Real.sqrt 2 + (2 - u) * d / 3))).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable
      (fun u : ℝ => Real.sqrt u * Real.sqrt (2 + (2 - u) * d)) volume 0 1 :=
    (by fun_prop : Continuous
      (fun u : ℝ => Real.sqrt u * Real.sqrt (2 + (2 - u) * d))).intervalIntegrable 0 1
  have hint := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) h₁ h₂
    (fun u hu => mul_le_mul_of_nonneg_left
      (sqrt_linear_minorant ((2 - u) * d) (by nlinarith [hu.1, hu.2])
        (by nlinarith [hu.1, hu.2])) (Real.sqrt_nonneg u))
  rw [integral_linear_minorant] at hint
  have hs := Certificate.sqrt_two_bracket.1
  linarith

theorem diskIntegral_factorization (d : ℝ) (hd : 0 ≤ d) :
    diskIntegral d = 2 * d * Real.sqrt d *
      ∫ u in (0 : ℝ)..1, Real.sqrt u * Real.sqrt (2 + (2 - u) * d) := by
  unfold diskIntegral
  have heq : (fun u : ℝ => Real.sqrt u * Real.sqrt (2 * d + (2 - u) * d ^ 2)) =
      fun u : ℝ => Real.sqrt d *
        (Real.sqrt u * Real.sqrt (2 + (2 - u) * d)) := by
    funext u
    rw [show 2 * d + (2 - u) * d ^ 2 = d * (2 + (2 - u) * d) by ring,
      Real.sqrt_mul hd]
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  ring

/-- The disk minorant used in Section 7, proved by pointwise comparison and
exact integration. This theorem contains no hypotheses about unknown integrals. -/
theorem diskMinorant_le_diskIntegral (d : ℝ) (hd : 0 ≤ d) (hmax : d ≤ 5 / 24) :
    Combination.diskMinorant d ≤ diskIntegral d := by
  rw [diskIntegral_factorization d hd]
  have hprefactor : 0 ≤ 2 * d * Real.sqrt d := by positivity
  have h := mul_le_mul_of_nonneg_left (normalized_integral_lower_bound d hd hmax) hprefactor
  unfold Combination.diskMinorant
  nlinarith only [h]

/-- Concavity of the square root on the specific affine segment used by the
disk estimate, proved directly from a nonnegative square. -/
theorem disk_sqrt_chord (d u : ℝ) (hd : 0 ≤ d) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u) * Real.sqrt (2 * d + 2 * d ^ 2) +
      u * Real.sqrt (2 * d + d ^ 2) ≤
      Real.sqrt (2 * d + (2 - u) * d ^ 2) := by
  let a := Real.sqrt (2 * d + 2 * d ^ 2)
  let b := Real.sqrt (2 * d + d ^ 2)
  have ha : a ^ 2 = 2 * d + 2 * d ^ 2 := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = 2 * d + d ^ 2 := Real.sq_sqrt (by positivity)
  have hrem : 0 ≤ u * (1 - u) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hu1)) (sq_nonneg _)
  apply Real.le_sqrt_of_sq_le
  change ((1 - u) * a + u * b) ^ 2 ≤ 2 * d + (2 - u) * d ^ 2
  calc
    ((1 - u) * a + u * b) ^ 2 =
        (1 - u) * a ^ 2 + u * b ^ 2 - u * (1 - u) * (a - b) ^ 2 := by ring
    _ ≤ (1 - u) * a ^ 2 + u * b ^ 2 := sub_le_self _ hrem
    _ = 2 * d + (2 - u) * d ^ 2 := by rw [ha, hb]; ring

theorem integral_sqrt_chord (a b : ℝ) :
    (∫ u in (0 : ℝ)..1, Real.sqrt u * ((1 - u) * a + u * b)) =
      4 * a / 15 + 2 * b / 5 := by
  have h₁ : IntervalIntegrable (fun u : ℝ => Real.sqrt u) volume 0 1 :=
    Real.continuous_sqrt.intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun u : ℝ => u * Real.sqrt u) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => u * Real.sqrt u)).intervalIntegrable 0 1
  have heq : (fun u : ℝ => Real.sqrt u * ((1 - u) * a + u * b)) =
      fun u : ℝ => a * Real.sqrt u + (b - a) * (u * Real.sqrt u) := by
    funext u
    ring
  rw [heq, intervalIntegral.integral_add (h₁.const_mul _) (h₂.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sqrt, integral_mul_sqrt]
  ring

theorem normalizedDiskIntegral_chord (d : ℝ) (hd : 0 ≤ d) :
    8 / 15 * Real.sqrt (2 * d + 2 * d ^ 2) +
      4 / 5 * Real.sqrt (2 * d + d ^ 2) ≤ normalizedDiskIntegral d := by
  have h₁ : IntervalIntegrable
      (fun u : ℝ => Real.sqrt u * ((1 - u) * Real.sqrt (2 * d + 2 * d ^ 2) +
        u * Real.sqrt (2 * d + d ^ 2))) volume 0 1 :=
    (by fun_prop : Continuous
      (fun u : ℝ => Real.sqrt u * ((1 - u) * Real.sqrt (2 * d + 2 * d ^ 2) +
        u * Real.sqrt (2 * d + d ^ 2)))).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable
      (fun u : ℝ => Real.sqrt u * Real.sqrt (2 * d + (2 - u) * d ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous
      (fun u : ℝ => Real.sqrt u * Real.sqrt (2 * d + (2 - u) * d ^ 2))).intervalIntegrable 0 1
  have hint := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) h₁ h₂
    (fun u hu => mul_le_mul_of_nonneg_left (disk_sqrt_chord d u hd hu.1 hu.2)
      (Real.sqrt_nonneg u))
  rw [integral_sqrt_chord] at hint
  unfold normalizedDiskIntegral
  linarith

/-- These two affine minorants replace differentiation of a parameterized
integral in the original proof of the remaining width range. -/
theorem large_width_root_minorants (d : ℝ) (hd : 5 / 24 ≤ d) :
    d + 1 / 2 ≤ Real.sqrt (2 * d + 2 * d ^ 2) ∧
      d + 7 / 15 ≤ Real.sqrt (2 * d + d ^ 2) := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (d - 5 / 24)]
  · apply Real.le_sqrt_of_sq_le
    nlinarith

theorem normalizedDiskIntegral_large_lower_bound (d : ℝ) (hd : 5 / 24 ≤ d) :
    4 / 3 * d + 16 / 25 ≤ normalizedDiskIntegral d := by
  have hchord := normalizedDiskIntegral_chord d (by linarith)
  obtain ⟨ha, hb⟩ := large_width_root_minorants d hd
  linarith

/-- Section 7.2 on `5/24 ≤ d ≤ 3/10`, with the disk integral established
analytically. The only unproved inputs here are the named geometric estimates. -/
theorem large_parameter_positive_of_estimates
    (d h I₁ I₂ : ℝ) (hdmin : 5 / 24 ≤ d) (hdmax : d ≤ 3 / 10)
    (hh : d ≤ h)
    (hcentral : (29 / 125 + 3 / 10 * d) * h ≤ I₁)
    (hdisk : diskIntegral d ≤ I₂) :
    0 < I₁ + I₂ - d * (1 + h) := by
  have hdpos : 0 < d := by linarith
  have hcoefficient : 0 ≤ (29 : ℝ) / 125 - 7 / 10 * d := by linarith
  have hheight := mul_nonneg hcoefficient (sub_nonneg.mpr hh)
  have hnormalized := normalizedDiskIntegral_large_lower_bound d hdmin
  have hscaled := mul_le_mul_of_nonneg_left hnormalized (le_of_lt hdpos)
  rw [← diskIntegral_eq_mul_normalized] at hscaled
  have hremaining : 0 < (19 : ℝ) / 30 * d - 16 / 125 := by linarith
  have hpositive := mul_pos hdpos hremaining
  nlinarith only [hcentral, hdisk, hheight, hscaled, hpositive]

/-- The scalar conclusion with the disk-minorant hypothesis discharged. -/
theorem scalar_positive_of_geometric_estimates
    (d h T I₁ I₂ : ℝ) (hd : 0 < d) (hdmax : d ≤ 5 / 24)
    (hh : d ≤ h) (hT : 1 ≤ T)
    (hcentral : (29 / 250 + 3 / 5 * min d (1 / 6)) * h +
      29 / 250 * (T - 1) ≤ I₁)
    (harc : 3 * d / 2 * (433 / 250 - T) + d ^ 2 / 6 ≤ I₂)
    (hdisk : diskIntegral d ≤ I₂) :
    0 < I₁ + I₂ - d * (1 + h) :=
  Combination.scalar_positive_of_estimates d h T I₁ I₂ (diskIntegral d)
    hd hdmax hh hT hcentral harc hdisk
    (diskMinorant_le_diskIntegral d (le_of_lt hd) hdmax)

#print axioms diskMinorant_le_diskIntegral

end TranslationCover.DiskIntegral
