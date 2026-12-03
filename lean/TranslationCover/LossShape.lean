import TranslationCover.Profile

/-!
# Shape properties of the weighted chord loss

The paired curvature argument is implemented through monotonicity of first
derivatives.  This avoids differentiating the corner of the symmetric density.
-/

namespace TranslationCover.LossShape

open TranslationCover.Certificate TranslationCover.Profile Set MeasureTheory

noncomputable section

theorem rhoLeft_hasDerivAt (x : ℝ) (hx : 0 < x) (hx2 : x < 2) :
    HasDerivAt (rhoLeft centralB)
      (centralB / Real.sqrt (x * (2 - x)) ^ 3) x := by
  have hrad : 0 < x * (2 - x) := mul_pos hx (by linarith)
  have hs : Real.sqrt (x * (2 - x)) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  have hsq : Real.sqrt (x * (2 - x)) ^ 2 = x * (2 - x) := Real.sq_sqrt hrad.le
  have hnorm : Real.sqrt (x * (2 - x)) ^ 2 + (1 - x) ^ 2 = 1 := by nlinarith
  have hquad : HasDerivAt (fun y : ℝ => y * (2 - y)) (2 - 2 * x) x := by
    convert (hasDerivAt_id x).mul ((hasDerivAt_const x 2).sub (hasDerivAt_id x)) using 1 <;>
      simp only [id_eq] <;> ring
  have hnum : HasDerivAt (fun y : ℝ => centralB * (1 - y)) (-centralB) x := by
    convert (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).const_mul centralB) using 1 <;> ring
  have hdiv := hnum.div (hquad.sqrt hrad.ne') hs
  unfold rhoLeft
  convert (hasDerivAt_const x ((3 : ℝ) / 2)).sub hdiv using 1
  field_simp only [hs]
  linear_combination -2 * centralB * Real.sqrt (x * (2 - x)) ^ 3 * hnorm

theorem rhoLeft_concave : ConcaveOn ℝ (Icc centralC ((1 : ℝ) / 2)) (rhoLeft centralB) := by
  have hd (x : ℝ) (hx : x ∈ Icc centralC ((1 : ℝ) / 2)) :=
    rhoLeft_hasDerivAt x (centralC_pos.trans_le hx.1) (by linarith [hx.2])
  have hanti : AntitoneOn (deriv (rhoLeft centralB)) (interior (Icc centralC ((1 : ℝ) / 2))) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv, (hd y ⟨hy.1.le, hy.2.le⟩).deriv]
    have hx0 := centralC_pos.trans hx.1
    have hy0 := centralC_pos.trans hy.1
    have hxrad : 0 < x * (2 - x) := mul_pos hx0 (by linarith [hx.2])
    have hyrad : 0 < y * (2 - y) := mul_pos hy0 (by linarith [hy.2])
    have hr : x * (2 - x) ≤ y * (2 - y) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2 - x - y by linarith [hx.2, hy.2])]
    have hsqrt := Real.sqrt_le_sqrt hr
    have hpow : Real.sqrt (x * (2 - x)) ^ 3 ≤ Real.sqrt (y * (2 - y)) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 3
    exact div_le_div_of_nonneg_left (by linarith [half_lt_centralB])
      (pow_pos (Real.sqrt_pos.mpr hxrad) 3) hpow
  exact hanti.concaveOn_of_deriv (convex_Icc _ _)
    (rhoLeft_continuousOn centralB centralC ((1 : ℝ) / 2) centralC_pos le_rfl)
    (by intro x hx; rw [interior_Icc] at hx; exact (hd x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt)

theorem density_concave : ConcaveOn ℝ (Icc centralC centralB) centralDensity := by
  let f : ℝ → ℝ := fun x => min x (1 - x)
  have himage : f '' Icc centralC centralB = Icc centralC ((1 : ℝ) / 2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      constructor
      · apply le_min hx.1
        unfold centralC
        linarith [hx.2]
      · by_cases h : x ≤ (1 : ℝ) / 2
        · exact (min_le_left x (1 - x)).trans h
        · exact (min_le_right x (1 - x)).trans (by linarith)
    · intro hy
      refine ⟨y, ⟨hy.1, hy.2.trans half_lt_centralB.le⟩, ?_⟩
      exact min_eq_left (by linarith [hy.2])
  have hfc : ConcaveOn ℝ (Icc centralC centralB) f := by
    exact (concaveOn_id (convex_Icc _ _)).inf
      ((concaveOn_const (1 : ℝ) (convex_Icc _ _)).sub (convexOn_id (convex_Icc _ _)))
  have hρc : ConcaveOn ℝ (f '' Icc centralC centralB) (rhoLeft centralB) := by
    rw [himage]
    exact rhoLeft_concave
  have hρm : MonotoneOn (rhoLeft centralB) (f '' Icc centralC centralB) := by
    rw [himage]
    intro x hx y hy hxy
    have h := density_monotone_half hx hy hxy
    simpa only [centralDensity_left x hx.2, centralDensity_left y hy.2] using h
  exact hρc.comp hfc hρm

/-- Equal-length increments of a concave function decrease as the interval moves right. -/
theorem concave_increment_antitone (f : ℝ → ℝ) (l r a b t : ℝ)
    (hf : ConcaveOn ℝ (Icc l r) f)
    (hla : l ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) (hbr : b + t ≤ r) :
    f (b + t) - f b ≤ f (a + t) - f a := by
  have haR : a ≤ b + t := by linarith
  rcases haR.eq_or_lt with heq | hlt
  · have hab' : a = b := by linarith
    have ht' : t = 0 := by linarith
    simp [hab', ht']
  have hsub := hf.subset (Icc_subset_Icc hla hbr) (convex_Icc a (b + t))
  have h1 := concave_secant_lower f a (b + t) b hsub hlt ⟨hab, by linarith⟩
  have h2 := concave_secant_lower f a (b + t) (a + t) hsub hlt ⟨by linarith, by linarith⟩
  have hid :
      ((b + t - b) * f a + (b - a) * f (b + t)) / (b + t - a) +
      ((b + t - (a + t)) * f a + (a + t - a) * f (b + t)) / (b + t - a) =
      f a + f (b + t) := by
    have hn : b + t - a ≠ 0 := by linarith
    field_simp [hn]
    <;> ring
  linarith

end

end TranslationCover.LossShape
