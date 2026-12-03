import TranslationCover.Basic

/-!
# The arithmetic consequence of the perimeter lower bound

The perimeter inequality for general convex bodies is an explicit hypothesis;
this module does not assert a formal proof of Cauchy's perimeter formula.
-/

noncomputable section

namespace TranslationCover

theorem perimeter_estimate_implies_strict {A L : ℝ}
    (hL : (13 : ℝ) / 10 ≤ L) (hA : Real.pi * L / 4 ≤ A) : optimalArea < A := by
  have hs : Real.sqrt 3 < (26 : ℝ) / 15 := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 26 / 15)).mpr
    norm_num
  have hpi := Real.pi_gt_three
  have hbase : Real.pi * (13 / 10) / 4 ≤ A := by
    nlinarith [mul_nonneg Real.pi_nonneg (sub_nonneg.mpr hL)]
  unfold optimalArea
  linarith

end TranslationCover
