import TranslationCover.Certificate

/-!
# Algebraic verification of the two-tangent majorant

The tangent bounds used in Appendix A can be proved by squaring and factoring
instead of appealing to a concavity calculation.  This file connects the
rational tangent coefficients to the actual square-root density.
-/

namespace TranslationCover.Certificate

noncomputable section

def rhoLeft (b x : ℝ) : ℝ := 3 / 2 - b * (1 - x) / Real.sqrt (x * (2 - x))

def tangentMajorant (x : ℝ) : ℝ :=
  min (tangentSlope1 * x + tangentIntercept1)
      (tangentSlope2 * x + tangentIntercept2)

theorem ratio_tangent_one (x : ℝ) (hx : 0 < x) (hu : x ≤ (1 : ℝ) / 2) :
    (61 - 125 * x) / 27 ≤ (1 - x) / Real.sqrt (x * (2 - x)) := by
  have hrad : 0 < x * (2 - x) := mul_pos hx (by linarith)
  have hs : 0 < Real.sqrt (x * (2 - x)) := Real.sqrt_pos.mpr hrad
  have hy : 0 ≤ (1 : ℝ) / 2 - x := by linarith
  have hfactor : (1 - x) ^ 2 - ((61 - 125 * x) / 27) ^ 2 * (x * (2 - x)) =
      (5 * x - 1) ^ 2 / 729 *
        (625 * (1 / 2 - x) ^ 2 + 985 * (1 / 2 - x) + 321 / 4) := by ring
  have hdiff : 0 ≤ (1 - x) ^ 2 - ((61 - 125 * x) / 27) ^ 2 * (x * (2 - x)) := by
    rw [hfactor]
    positivity
  apply (le_div_iff₀ hs).mpr
  apply le_of_sq_le_sq _ (by linarith)
  rw [mul_pow, Real.sq_sqrt hrad.le]
  linarith

theorem ratio_tangent_two (x : ℝ) (hx : 0 < x) (hu : x ≤ (1 : ℝ) / 2) :
    (98 - 125 * x) / 64 ≤ (1 - x) / Real.sqrt (x * (2 - x)) := by
  have hrad : 0 < x * (2 - x) := mul_pos hx (by linarith)
  have hs : 0 < Real.sqrt (x * (2 - x)) := Real.sqrt_pos.mpr hrad
  have hy : 0 ≤ (1 : ℝ) / 2 - x := by linarith
  have hfactor : (1 - x) ^ 2 - ((98 - 125 * x) / 64) ^ 2 * (x * (2 - x)) =
      (5 * x - 2) ^ 2 / 4096 *
        (625 * (1 / 2 - x) ^ 2 + 1105 * (1 / 2 - x) + 1261 / 4) := by ring
  have hdiff : 0 ≤ (1 - x) ^ 2 - ((98 - 125 * x) / 64) ^ 2 * (x * (2 - x)) := by
    rw [hfactor]
    positivity
  apply (le_div_iff₀ hs).mpr
  apply le_of_sq_le_sq _ (by linarith)
  rw [mul_pow, Real.sq_sqrt hrad.le]
  linarith

theorem rho_le_tangent_one (b x : ℝ) (hb : bLower ≤ b)
    (hx : 0 < x) (hu : x ≤ (1 : ℝ) / 2) :
    rhoLeft b x ≤ tangentSlope1 * x + tangentIntercept1 := by
  have hf : 0 ≤ (1 - x) / Real.sqrt (x * (2 - x)) :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h := (mul_le_mul_of_nonneg_left (ratio_tangent_one x hx hu)
    (by norm_num [bLower] : 0 ≤ bLower)).trans
    (mul_le_mul_of_nonneg_right hb hf)
  have heq : (3 : ℝ) / 2 - bLower * ((61 - 125 * x) / 27) =
      tangentSlope1 * x + tangentIntercept1 := by
    norm_num [tangentSlope1, tangentIntercept1, bLower]
    ring
  rw [← heq]
  unfold rhoLeft
  rw [mul_div_assoc]
  linarith

theorem rho_le_tangent_two (b x : ℝ) (hb : bLower ≤ b)
    (hx : 0 < x) (hu : x ≤ (1 : ℝ) / 2) :
    rhoLeft b x ≤ tangentSlope2 * x + tangentIntercept2 := by
  have hf : 0 ≤ (1 - x) / Real.sqrt (x * (2 - x)) :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h := (mul_le_mul_of_nonneg_left (ratio_tangent_two x hx hu)
    (by norm_num [bLower] : 0 ≤ bLower)).trans
    (mul_le_mul_of_nonneg_right hb hf)
  have heq : (3 : ℝ) / 2 - bLower * ((98 - 125 * x) / 64) =
      tangentSlope2 * x + tangentIntercept2 := by
    norm_num [tangentSlope2, tangentIntercept2, bLower]
    ring
  rw [← heq]
  unfold rhoLeft
  rw [mul_div_assoc]
  linarith

theorem rho_le_tangentMajorant (b x : ℝ) (hb : bLower ≤ b)
    (hx : 0 < x) (hu : x ≤ (1 : ℝ) / 2) :
    rhoLeft b x ≤ tangentMajorant x :=
  le_min (rho_le_tangent_one b x hb hx hu) (rho_le_tangent_two b x hb hx hu)

theorem tangentMajorant_nonneg (x : ℝ) (hx : cLower ≤ x) :
    0 ≤ tangentMajorant x := by
  unfold tangentMajorant
  apply le_min
  · norm_num [tangentSlope1, tangentIntercept1, bLower, cLower, bUpper] at *
    linarith
  · norm_num [tangentSlope2, tangentIntercept2, bLower, cLower, bUpper] at *
    linarith

theorem tangentMajorant_left (x : ℝ) (hx : x ≤ tangentBreakpoint) :
    tangentMajorant x = tangentSlope1 * x + tangentIntercept1 := by
  unfold tangentMajorant
  apply min_eq_left
  norm_num [tangentSlope1, tangentSlope2, tangentIntercept1,
    tangentIntercept2, tangentBreakpoint, bLower] at *
  linarith

theorem tangentMajorant_right (x : ℝ) (hx : tangentBreakpoint ≤ x) :
    tangentMajorant x = tangentSlope2 * x + tangentIntercept2 := by
  unfold tangentMajorant
  apply min_eq_right
  norm_num [tangentSlope1, tangentSlope2, tangentIntercept1,
    tangentIntercept2, tangentBreakpoint, bLower] at *
  linarith

theorem continuous_tangentMajorant : Continuous tangentMajorant := by
  unfold tangentMajorant
  fun_prop

theorem H_eq_majorant_integral (v : ℝ) (hv : tangentBreakpoint ≤ v) :
    H v = ∫ x in cLower..v, (v - x) * tangentMajorant x := by
  have hz : cLower ≤ tangentBreakpoint := by
    norm_num [cLower, bUpper, tangentBreakpoint]
  have hf : Continuous (fun x : ℝ => (v - x) * tangentMajorant x) :=
    (continuous_const.sub continuous_id).mul continuous_tangentMajorant
  have hleft : (∫ x in cLower..tangentBreakpoint, (v - x) * tangentMajorant x) =
      ∫ x in cLower..tangentBreakpoint, (v - x) *
        (tangentSlope1 * x + tangentIntercept1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hz] at hx
    dsimp only
    rw [tangentMajorant_left x hx.2]
  have hright : (∫ x in tangentBreakpoint..v, (v - x) * tangentMajorant x) =
      ∫ x in tangentBreakpoint..v, (v - x) *
        (tangentSlope2 * x + tangentIntercept2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hv] at hx
    dsimp only
    rw [tangentMajorant_right x hx.1]
  rw [H_eq_integrals, ← hleft, ← hright]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

theorem H_nonneg (v : ℝ) (hv : tangentBreakpoint ≤ v) : 0 ≤ H v := by
  have hz : cLower ≤ tangentBreakpoint := by
    norm_num [cLower, bUpper, tangentBreakpoint]
  rw [H_eq_majorant_integral v hv]
  apply intervalIntegral.integral_nonneg (hz.trans hv)
  intro x hx
  exact mul_nonneg (sub_nonneg.mpr hx.2) (tangentMajorant_nonneg x hx.1)

theorem rhoLeft_continuousOn (b c v : ℝ) (hc : 0 < c) (hv : v ≤ (1 : ℝ) / 2) :
    ContinuousOn (rhoLeft b) (Set.Icc c v) := by
  unfold rhoLeft
  apply ContinuousOn.sub continuousOn_const
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro x hx
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    exact mul_pos (hc.trans_le hx.1) (by linarith [hx.2])

/-- Enlarging both endpoints and the weight produces the single rational bound `H`. -/
theorem weighted_rho_integral_le_H (b c v w : ℝ) (hb : bLower ≤ b)
    (hc : cLower ≤ c) (hcv : c ≤ v) (hvw : v ≤ w)
    (hw : tangentBreakpoint ≤ w) (hhalf : w ≤ (1 : ℝ) / 2) :
    (∫ x in c..v, (v - x) * rhoLeft b x) ≤ H w := by
  have hcpos : 0 < c := by
    have : (0 : ℝ) < cLower := by norm_num [cLower, bUpper]
    exact this.trans_le hc
  have hcont := rhoLeft_continuousOn b c v hcpos (hvw.trans hhalf)
  have hf : ContinuousOn (fun x : ℝ => (v - x) * rhoLeft b x) (Set.Icc c v) :=
    (continuousOn_const.sub continuousOn_id).mul hcont
  have hg : Continuous (fun x : ℝ => (w - x) * tangentMajorant x) :=
    (continuous_const.sub continuous_id).mul continuous_tangentMajorant
  have hfirst : (∫ x in c..v, (v - x) * rhoLeft b x) ≤
      ∫ x in c..v, (w - x) * tangentMajorant x := by
    apply intervalIntegral.integral_mono_on hcv (hf.intervalIntegrable_of_Icc hcv)
      (hg.intervalIntegrable _ _)
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left
      (rho_le_tangentMajorant b x hb (hcpos.trans_le hx.1) (hx.2.trans (hvw.trans hhalf)))
      (sub_nonneg.mpr hx.2)
    have h2 := mul_le_mul_of_nonneg_right
      (show v - x ≤ w - x by linarith) (tangentMajorant_nonneg x (hc.trans hx.1))
    exact h1.trans h2
  have hsecond : (∫ x in c..v, (w - x) * tangentMajorant x) ≤
      ∫ x in cLower..w, (w - x) * tangentMajorant x := by
    apply intervalIntegral.integral_mono_interval hc hcv hvw
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
      exact mul_nonneg (sub_nonneg.mpr hx.2) (tangentMajorant_nonneg x hx.1.le)
    · exact hg.intervalIntegrable _ _
  rw [H_eq_majorant_integral w hw]
  exact hfirst.trans hsecond

def leftChordLoss (b c v : ℝ) : ℝ :=
  (∫ x in c..v, (v - x) * rhoLeft b x) / (v - c)

theorem leftChordLoss_le_rational (b c v : ℝ) (hb : bLower ≤ b)
    (hc : cLower ≤ c) (hcu : c ≤ cUpper) (hvc : cUpper < v)
    (hv : tangentBreakpoint ≤ v) (hhalf : v ≤ (1 : ℝ) / 2) :
    leftChordLoss b c v ≤ H v / (v - cUpper) := by
  have hcv : c < v := hcu.trans_lt hvc
  have hnum := weighted_rho_integral_le_H b c v v hb hc hcv.le le_rfl hv hhalf
  unfold leftChordLoss
  calc
    (∫ x in c..v, (v - x) * rhoLeft b x) / (v - c) ≤ H v / (v - c) :=
      div_le_div_of_nonneg_right hnum (sub_nonneg.mpr hcv.le)
    _ ≤ H v / (v - cUpper) := by
      apply (div_le_div_iff₀ (sub_pos.mpr hcv) (sub_pos.mpr hvc)).mpr
      exact mul_le_mul_of_nonneg_left (by linarith) (H_nonneg v hv)

/-- The three analytic chord losses satisfy the exact bounds in Appendix A. -/
theorem three_chord_loss_bounds (b c : ℝ) (hb : bLower ≤ b)
    (hc : cLower ≤ c) (hcu : c ≤ cUpper) :
    leftChordLoss b c ((1 : ℝ) / 3) < (3 : ℝ) / 80 ∧
    leftChordLoss b c ((1 : ℝ) / 2) < (3 : ℝ) / 32 ∧
    leftChordLoss b c (c + (1 : ℝ) / 6) < (1 : ℝ) / 32 := by
  have h1 := leftChordLoss_le_rational b c ((1 : ℝ) / 3) hb hc hcu
    (by norm_num [cUpper, bLower]) (by norm_num [tangentBreakpoint]) (by norm_num)
  have h2 := leftChordLoss_le_rational b c ((1 : ℝ) / 2) hb hc hcu
    (by norm_num [cUpper, bLower]) (by norm_num [tangentBreakpoint]) le_rfl
  refine ⟨h1.trans_lt chord_loss_bounds.1, h2.trans_lt chord_loss_bounds.2.1, ?_⟩
  have h3 := weighted_rho_integral_le_H b c (c + (1 : ℝ) / 6)
    (cUpper + (1 : ℝ) / 6) hb hc (by linarith) (by linarith)
    (by norm_num [cUpper, bLower, tangentBreakpoint])
    (by norm_num [cUpper, bLower])
  unfold leftChordLoss
  have hden : c + (1 : ℝ) / 6 - c = (1 : ℝ) / 6 := by ring
  rw [hden]
  have hcalc := chord_loss_bounds.2.2
  linarith

theorem actual_three_chord_loss_bounds :
    leftChordLoss (Real.sqrt 3 / 2) (1 - Real.sqrt 3 / 2) ((1 : ℝ) / 3) <
      (3 : ℝ) / 80 ∧
    leftChordLoss (Real.sqrt 3 / 2) (1 - Real.sqrt 3 / 2) ((1 : ℝ) / 2) <
      (3 : ℝ) / 32 ∧
    leftChordLoss (Real.sqrt 3 / 2) (1 - Real.sqrt 3 / 2)
      (1 - Real.sqrt 3 / 2 + (1 : ℝ) / 6) < (1 : ℝ) / 32 := by
  have hlo := sqrt_three_bracket.1
  have hhi := sqrt_three_bracket.2
  apply three_chord_loss_bounds
  · norm_num [bLower]
    linarith
  · norm_num [cLower, bUpper]
    linarith
  · norm_num [cUpper, bLower]
    linarith

theorem central_chord_test :
    (4 * (Real.sqrt 3 / 2) - 3) -
      leftChordLoss (Real.sqrt 3 / 2) (1 - Real.sqrt 3 / 2) ((1 : ℝ) / 3) -
      leftChordLoss (Real.sqrt 3 / 2) (1 - Real.sqrt 3 / 2) ((1 : ℝ) / 2) >
      (4 * (Real.sqrt 3 / 2) - 3) / 2 + (1 : ℝ) / 10 := by
  have h1 := actual_three_chord_loss_bounds.1
  have h2 := actual_three_chord_loss_bounds.2.1
  have hb := sqrt_three_bracket.1
  linarith

end

end TranslationCover.Certificate
