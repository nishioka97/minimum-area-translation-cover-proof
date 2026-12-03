import TranslationCover.ArcIntegral
import TranslationCover.Profile

/-!
# Integrating a circular lower bound anchored at one section point

When the anchor lies past the integration interval, its chord still gives the
same bound after the circular contribution is truncated to length zero.
-/

noncomputable section

open Set MeasureTheory

namespace TranslationCover.Alignment

theorem anchor_arc_integral_lower (F : ℝ → ℝ) (q d L p H : ℝ)
    (hd : 0 < d) (hdL : d ≤ L) (hp0 : 0 ≤ p) (hp2d : p ≤ 2 * d) (hpL : p ≤ L)
    (hcont : ContinuousOn F (Icc 0 L)) (hconc : ConcaveOn ℝ (Icc 0 L) F)
    (hn : ∀ x ∈ Icc 0 L, 0 ≤ F x) (hHp : H ≤ F p)
    (harc : ∀ x ∈ Icc p d, H + arcRise q (x - p) ≤ F x) :
    (d - p / 2) * H + arcIntegral q (max 0 (d - p)) ≤ ∫ x in (0 : ℝ)..d, F x := by
  have h0L : 0 ≤ L := hd.le.trans hdL
  have hF0 : 0 ≤ F 0 := hn 0 ⟨le_rfl, h0L⟩
  have hsubd : Icc (0 : ℝ) d ⊆ Icc 0 L := Icc_subset_Icc le_rfl hdL
  have hid : IntervalIntegrable F volume 0 d :=
    (hcont.mono hsubd).intervalIntegrable_of_Icc hd.le
  by_cases hpd : p ≤ d
  · rw [max_eq_right (sub_nonneg.mpr hpd)]
    have hsubp : Icc (0 : ℝ) p ⊆ Icc 0 L := Icc_subset_Icc le_rfl hpL
    have hsubpd : Icc p d ⊆ Icc (0 : ℝ) L := Icc_subset_Icc hp0 hdL
    have hleft := Profile.concave_integral_lower F 0 p hp0
      (hcont.mono hsubp) (hconc.subset hsubp (convex_Icc _ _))
    have hip : IntervalIntegrable F volume 0 p :=
      (hcont.mono hsubp).intervalIntegrable_of_Icc hp0
    have hipd : IntervalIntegrable F volume p d :=
      (hcont.mono hsubpd).intervalIntegrable_of_Icc hpd
    have hrise : Continuous (fun x : ℝ => arcRise q (x - p)) :=
      (arcRise_continuous q).comp (continuous_id.sub continuous_const)
    have hright := intervalIntegral.integral_mono_on hpd
      ((continuous_const.add hrise).intervalIntegrable p d) hipd harc
    have heval : (∫ x in p..d, H + arcRise q (x - p)) =
        (d - p) * H + arcIntegral q (d - p) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hrise.intervalIntegrable p d),
        intervalIntegral.integral_const, intervalIntegral.integral_comp_sub_right]
      simp only [sub_self, smul_eq_mul, arcIntegral]
    rw [heval] at hright
    have hsum := intervalIntegral.integral_add_adjacent_intervals hip hipd
    have hn0 := mul_nonneg hp0 hF0
    have hnH := mul_nonneg hp0 (sub_nonneg.mpr hHp)
    nlinarith
  · have hdp : d < p := lt_of_not_ge hpd
    have hp : 0 < p := hd.trans hdp
    rw [max_eq_left (sub_nonpos.mpr hdp.le)]
    have harc0 : arcIntegral q 0 = 0 := by simp [arcIntegral]
    rw [harc0, add_zero]
    by_cases hH : 0 ≤ H
    · have hsubp : Icc (0 : ℝ) p ⊆ Icc 0 L := Icc_subset_Icc le_rfl hpL
      have hpoint : ∀ x ∈ Icc (0 : ℝ) d, x * H / p ≤ F x := by
        intro x hx
        have hxp : x ≤ p := hx.2.trans hdp.le
        have hs := Profile.concave_secant_lower F 0 p x
          (hconc.subset hsubp (convex_Icc _ _)) hp ⟨hx.1, hxp⟩
        simp only [sub_zero] at hs
        have hbase := mul_nonneg (sub_nonneg.mpr hxp) hF0
        have hh := mul_nonneg hx.1 (sub_nonneg.mpr hHp)
        exact (div_le_div_of_nonneg_right (by nlinarith : x * H ≤ (p - x) * F 0 + x * F p)
          hp.le).trans hs
      have hminor : Continuous (fun x : ℝ => x * H / p) := by fun_prop
      have hint := intervalIntegral.integral_mono_on hd.le
        (hminor.intervalIntegrable 0 d) hid hpoint
      have heval : (∫ x in (0 : ℝ)..d, x * H / p) = H * d ^ 2 / (2 * p) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const, integral_id]
        ring
      rw [heval] at hint
      have hcoeff : (d - p / 2) * H ≤ H * d ^ 2 / (2 * p) := by
        apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hp)).mpr
        nlinarith [mul_nonneg (sq_nonneg (d - p)) hH]
      exact hcoeff.trans hint
    · have hle : (d - p / 2) * H ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt (lt_of_not_ge hH))
      exact hle.trans (intervalIntegral.integral_nonneg hd.le (fun x hx => hn x (hsubd hx)))

end TranslationCover.Alignment
