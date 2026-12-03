import TranslationCover.GeneralNormalization
import TranslationCover.StrictFromEstimates
import TranslationCover.LargeWidth

/-!
# Area from concave sections, and an alternative to the perimeter estimate

A nonnegative concave section function encloses a triangle below either side
of each of its points. Its integral is therefore at least half the strip width
times its maximum. Combined with the disk end bound, this controls large
widths using a fixed central estimate; no perimeter is postulated here.
-/

noncomputable section

open Set MeasureTheory Metric
open scoped Pointwise

namespace TranslationCover

theorem integral_affine_real (a b A B : ℝ) :
    (∫ x in a..b, A * x + B) = A * (b ^ 2 - a ^ 2) / 2 + B * (b - a) := by
  have hi : IntervalIntegrable (fun x : ℝ => A * x) volume a b :=
    (by fun_prop : Continuous (fun x : ℝ => A * x)).intervalIntegrable a b
  have hj : IntervalIntegrable (fun _ : ℝ => B) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add hi hj]
  rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem concave_chord_integral_lower_bound {W : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn W (Icc a b)) (hf : ConcaveOn ℝ (Icc a b) W) :
    (b - a) * (W a + W b) / 2 ≤ ∫ x in a..b, W x := by
  rcases eq_or_lt_of_le hab with he | hlt
  · subst b
    simp
  have hpos : 0 < b - a := sub_pos.mpr hlt
  let A : ℝ := (W b - W a) / (b - a)
  let B : ℝ := (b * W a - a * W b) / (b - a)
  have hpoint : ∀ x ∈ Icc a b, A * x + B ≤ W x := by
    intro x hx
    have ha : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hpos.le
    have hb : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
    have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
      field_simp <;> ring
    have harg : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
      simp only [smul_eq_mul]
      field_simp <;> ring
    have h := hf.2 (show a ∈ Icc a b from ⟨le_refl _, hab⟩)
      (show b ∈ Icc a b from ⟨hab, le_refl _⟩) ha hb hsum
    rw [harg] at h
    convert h using 1 <;> simp only [smul_eq_mul] <;> dsimp only [A, B] <;> ring
  have hW : IntervalIntegrable W volume a b := hc.intervalIntegrable_of_Icc hab
  have hline : IntervalIntegrable (fun x : ℝ => A * x + B) volume a b :=
    (by fun_prop : Continuous (fun x : ℝ => A * x + B)).intervalIntegrable a b
  have hint := intervalIntegral.integral_mono_on hab
    hline hW hpoint
  rw [integral_affine_real] at hint
  have heval : A * (b ^ 2 - a ^ 2) / 2 + B * (b - a) =
      (b - a) * (W a + W b) / 2 := by
    dsimp [A, B]
    field_simp <;> ring
  rwa [heval] at hint

theorem concave_half_value_le_integral {W : ℝ → ℝ} {L m : ℝ}
    (hL : 0 ≤ L) (hc : ContinuousOn W (Icc 0 L)) (hf : ConcaveOn ℝ (Icc 0 L) W)
    (hn : ∀ x ∈ Icc 0 L, 0 ≤ W x) (hm : m ∈ Icc 0 L) :
    L * W m / 2 ≤ ∫ x in (0 : ℝ)..L, W x := by
  have hleft : Icc (0 : ℝ) m ⊆ Icc 0 L := fun x hx => ⟨hx.1, hx.2.trans hm.2⟩
  have hright : Icc m L ⊆ Icc (0 : ℝ) L := fun x hx => ⟨hm.1.trans hx.1, hx.2⟩
  have hli := concave_chord_integral_lower_bound hm.1 (hc.mono hleft)
    (hf.subset hleft (convex_Icc _ _))
  have hri := concave_chord_integral_lower_bound hm.2 (hc.mono hright)
    (hf.subset hright (convex_Icc _ _))
  have hsum : (∫ x in (0 : ℝ)..m, W x) + (∫ x in m..L, W x) =
      ∫ x in (0 : ℝ)..L, W x := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono hleft).intervalIntegrable_of_Icc hm.1)
    ((hc.mono hright).intervalIntegrable_of_Icc hm.2)
  have hzero := mul_nonneg hm.1 (hn 0 ⟨le_rfl, hL⟩)
  have hend := mul_nonneg (sub_nonneg.mpr hm.2) (hn L ⟨hL, le_rfl⟩)
  nlinarith

theorem concave_half_maximum_le_integral {W : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hc : ContinuousOn W (Icc 0 L)) (hf : ConcaveOn ℝ (Icc 0 L) W)
    (hn : ∀ x ∈ Icc 0 L, 0 ≤ W x) :
    L * sSup (W '' Icc 0 L) / 2 ≤ ∫ x in (0 : ℝ)..L, W x := by
  have he := (isCompact_Icc.image_of_continuousOn hc).sSup_mem
    ((nonempty_Icc.mpr hL).image W)
  obtain ⟨m, hm, heq⟩ := he
  rw [← heq]
  exact concave_half_value_le_integral hL hc hf hn hm

theorem sectionMaximum_area_lower_bound {f g : ℝ → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hc : IsCompact (sectionBody f g (1 + d)))
    (hfc : ContinuousOn f (Icc 0 (1 + d))) (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f) (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hn : ∀ x ∈ Icc 0 (1 + d), 0 ≤ f x + g x) :
    (1 + d) * sectionMaximum f g d / 2 ≤ area (sectionBody f g (1 + d)) := by
  exact (concave_half_maximum_le_integral (by linarith) (hfc.add hgc) (hf.add hg) hn).trans
    (section_integral_le_area (by linarith) hfc hgc hn hc)

/-- A geometric area bound for every cover, derived through its actual
minimum-width sections. It does not use any central or arc estimate. -/
theorem minimumWidth_sq_half_le_area {K : Set Plane} (hK : IsConvexTranslationCover K) :
    minimumWidth K ^ 2 / 2 ≤ area K := by
  obtain ⟨f, g, hfg, ha, hfc, hgc, hf, hg, hfn, hgn, hdiff⟩ := exists_minimumWidth_sections hK
  let d := minimumWidth K - 1
  have hd : 0 ≤ d := sub_nonneg.mpr (minimumWidth_ge_one hK)
  have he : 1 + d = minimumWidth K := by dsimp [d]; ring
  rw [← he] at hfg ha hfc hgc hf hg hfn hgn hdiff ⊢
  have harea := sectionMaximum_area_lower_bound hd hfg.1 hfc hgc hf hg
    (fun x hx => add_nonneg (hfn x hx) (hgn x hx))
  have hheight := sectionMaximum_ge_width hd hfc hgc hdiff
  have hmul := mul_le_mul_of_nonneg_left hheight (show 0 ≤ 1 + d by linarith)
  rw [ha] at harea
  nlinarith

/-- For large widths, a fixed central coefficient and the geometric area
triangle suffice in place of a perimeter theorem. -/
theorem large_width_scalar_positive (d h A I₁ I₂ : ℝ)
    (hd : 3 / 10 ≤ d) (hh : d ≤ h) (hA : A ≤ 1)
    (htriangle : (1 + d) * (1 + h) / 2 ≤ A)
    (hcentral : 161 / 500 * h ≤ I₁) (hdisk : DiskIntegral.diskIntegral d ≤ I₂) :
    0 < I₁ + I₂ - d * (1 + h) := by
  have hdpos : 0 < d := by linarith
  have hhpos : 0 ≤ h := by linarith
  have hhn : h ≤ 3 / 5 := by
    have hp := mul_nonneg (show 0 ≤ d - 3 / 10 by linarith)
      (show 0 ≤ 1 + h by linarith)
    nlinarith
  have hdiskLower := DiskIntegral.normalizedDiskIntegral_large_lower_bound d (by linarith)
  have hscaled := mul_le_mul_of_nonneg_left hdiskLower hdpos.le
  rw [← DiskIntegral.diskIntegral_eq_mul_normalized] at hscaled
  by_cases hdsmall : d ≤ 161 / 500
  · have hmul := mul_nonneg (show 0 ≤ 161 / 500 - d by linarith) (sub_nonneg.mpr hh)
    have hpos := mul_pos hdpos (show 0 < d / 3 - 19 / 500 by linarith)
    nlinarith only [hcentral, hdisk, hscaled, hmul, hpos]
  · have hmul := mul_nonneg (show 0 ≤ d - 161 / 500 by linarith)
      (show 0 ≤ 3 / 5 - h by linarith)
    nlinarith [sq_nonneg (d - 9 / 25)]

theorem optimalArea_lt_one : optimalArea < 1 := by
  unfold optimalArea
  linarith [Real.pi_lt_d2, Certificate.sqrt_three_bracket.2]

/-- Once the fixed central estimate is supplied for the actual sliding
integral, every width at least `13/10` is excluded by elementary section
geometry. The central estimate remains explicit in this lemma. -/
theorem strict_large_width_of_fixed_central {f g : ℝ → ℝ} {d : ℝ}
    (hd : 3 / 10 ≤ d) (hc : IsCompact (sectionBody f g (1 + d)))
    (hfc : ContinuousOn f (Icc 0 (1 + d))) (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f) (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hn : ∀ x ∈ Icc 0 (1 + d), 0 ≤ f x + g x)
    (hdiff : closedBall (0 : Plane) (1 + d) ⊆
      sectionBody f g (1 + d) - sectionBody f g (1 + d))
    (hcentral : 161 / 500 * (sectionMaximum f g d - 1) ≤ slidingExcess f g d) :
    optimalArea < area (sectionBody f g (1 + d)) := by
  by_contra hnot
  have hA : area (sectionBody f g (1 + d)) ≤ optimalArea := le_of_not_gt hnot
  have hd0 : 0 ≤ d := by linarith
  have hheight := sectionMaximum_ge_width hd0 hfc hgc hdiff
  have htriangle := sectionMaximum_area_lower_bound hd0 hc hfc hgc hf hg hn
  have hdisk := EndDisk.diskIntegral_le_endMaximumCorrection f g d hd0 hfc hgc hf hg hdiff
  have hstrict := large_width_scalar_positive d (sectionMaximum f g d - 1)
    (area (sectionBody f g (1 + d))) (slidingExcess f g d)
    (Sliding.endMaximumCorrection (fun x => f x + g x) d)
    hd (by linarith) (hA.trans optimalArea_lt_one.le)
    (by convert htriangle using 1 <;> ring) hcentral hdisk
  have hidentity := Sliding.sliding_area_identity_intrinsic (fun x => f x + g x) d
    hd0 (hfc.add hgc) (hf.add hg)
  have harea := section_integral_le_area (by linarith) hfc hgc hn hc
  unfold slidingExcess sectionMaximum at hstrict
  linarith

theorem strict_of_minimumWidth_ge_three_halves {K : Set Plane}
    (hK : IsConvexTranslationCover K) (hw : 3 / 2 ≤ minimumWidth K) :
    optimalArea < area K := by
  have ha := minimumWidth_sq_half_le_area hK
  nlinarith [optimalArea_lt_one]

end TranslationCover
